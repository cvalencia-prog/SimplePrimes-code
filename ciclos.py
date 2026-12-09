# -*- coding: utf-8 -*-
# ciclos.py -- tiempos en gráficas soporte con ciclos (sección 5.3).
# Qué se mide: la Tabla 2 solo mide árboles al azar.  Aquí se comparan, en gráficas conexas al azar con ciclos,
#   el algoritmo exacto de la Proposición 5.4, aplicado como dice el texto (primero el Lema 5.3; después la prueba
#   del Teorema 3.6: si ningún generador está dominado se contesta «simple» de inmediato; si no, los vectores
#   dominantes de la Proposición 5.4), el algoritmo de rebanadas de Frobby (`frobby irrdecom`; las componentes se agrupan
#   por soporte: el ideal no es simple si y solo si dos componentes tienen el mismo soporte), el algoritmo incremental de todas
#   las cubiertas maximales (algoritmo (A) de cubiertas.py) e irreducibleDecomposition de Macaulay2.
# Se reusan no_simple_dominantes, no_simple_cubiertas y las convenciones de algoritmos.py, y minimalizar y dominados de
#   cubiertas.py.  Para contar los vectores M que examina la Proposición 5.4, se sustituye el módulo itertools dentro de
#   algoritmos.py por un envoltorio que cuenta los elementos del producto exterior (el de los M); el producto interior de las
#   biparticiones (con repeat=) no se cuenta.  Frobby y Macaulay2 llevan envoltorios propios, porque los de algoritmos.py solo
#   devuelven el número de componentes y aquí hace falta su soporte.
# Modelo al azar: familias de gráficas conexas con n vértices, n en NS = {8, 12, 16, 20, 24, 32}: un árbol recursivo al azar
#   (el vértice v se une a uno al azar de 0, ..., v-1) más aristas nuevas, elegidas al azar entre las que faltan, hasta tener
#     F1: n + n//4 aristas (unos pocos ciclos independientes),
#     F2: 2n aristas (más densa),
#     F3: n aristas (unicíclica);
#   un generador por arista con exponentes uniformes en {1,2,3}, y un lazo x_j^4 en cada vértice con probabilidad 1/2
#   (el modelo de la Tabla 2).  Cinco instancias por n y familia, con semilla fija por familia.
# Criterio de poda, fijado antes de calcular: límite LIM = 60 s por instancia y método; dentro de un mismo n se corren las
#   cinco instancias con cada método vivo, y un método deja de correrse para los n mayores en cuanto una instancia pasa del
#   límite.  La mediana se toma sobre las cinco, contando como > LIM una instancia que pasó del límite (si la tercera de las
#   cinco ordenadas pasó del límite, la celda dice «> 60»).
# Cotejos: (1) la Proposición 5.4 (con el Lema 5.3 y el Teorema 3.6) coincide con las cubiertas
#   maximales (A) en anticadenas pequeñas al azar de las tres familias (n de 3 a 7); (2) en cada instancia de los tiempos,
#   las respuestas de simplicidad de todos los métodos que terminan coinciden, y el número de componentes de (A), Macaulay2 y
#   Frobby coincide.  Si no, FALLA.
# Control negativo: la Proposición 5.4 sin la comprobación de maximalidad (sin_maximalidad=True en algoritmos.py) debe
#   discrepar de (A) en alguna anticadena del cotejo (1).
# Requiere Macaulay2 (M2) y Frobby (frobby) en el PATH.
# Uso: python3 ciclos.py [--rapido]   (--rapido: n en {8, 12} y dos instancias por n; termina en EXITO o FALLA).
import itertools, math, os, random, re, subprocess, sys, tempfile, time
import cubiertas as cb
import algoritmos as aa

RAPIDO = '--rapido' in sys.argv
NS = [8, 12, 16, 20, 24, 32] if not RAPIDO else [8, 12]
R = 5 if not RAPIDO else 2
LIM = 60.0
FAMILIAS = [('F1', lambda n: n + n // 4, 20261127), ('F2', lambda n: 2 * n, 20261128), ('F3', lambda n: n, 20261129)]


def di(s):
    print(s, flush=True)


# ------------------------------------------------------------------------------------------ contador de los vectores M
class _Contador:
    """Sustituye a itertools dentro de algoritmos.py: cuenta los elementos del producto de los M (sin repeat=)."""
    def __init__(self):
        self.k = 0

    def __getattr__(self, a):
        return getattr(itertools, a)

    def product(self, *a, **kw):
        if kw:
            return itertools.product(*a, **kw)
        return self._cuenta(itertools.product(*a))

    def _cuenta(self, it):
        for x in it:
            self.k += 1
            yield x


CONT = _Contador()
aa.itertools = CONT


# ------------------------------------------------------------------------------------------ instancias
def grafica_ciclos(rng, n, m, w=3, lazos=0.5, exp_lazo=4):
    """Gráfica conexa al azar con n vértices y m aristas; un generador por arista y lazos x_j^4 con probabilidad 1/2."""
    aristas = set()
    for v in range(1, n):
        aristas.add((rng.randrange(v), v))
    faltan = [(a, b) for a in range(n) for b in range(a + 1, n) if (a, b) not in aristas]
    rng.shuffle(faltan)
    for e in faltan[:max(0, m - len(aristas))]:
        aristas.add(e)
    G = set()
    for (a, b) in sorted(aristas):
        g = [0] * n
        g[a], g[b] = rng.randint(1, w), rng.randint(1, w)
        G.add(tuple(g))
    for v in range(n):
        if rng.random() < lazos:
            g = [0] * n
            g[v] = exp_lazo if exp_lazo else rng.randint(2, w)
            G.add(tuple(g))
    return cb.minimalizar(sorted(G)), len(aristas)


# ------------------------------------------------------------------------------------------ Proposición 5.4, como lo aplica el texto
def componentes(G, n):
    """Lema 5.3: los generadores agrupados por las componentes conexas de la gráfica soporte, reindexados."""
    padre = list(range(n))

    def raiz(x):
        while padre[x] != x:
            padre[x] = padre[padre[x]]
            x = padre[x]
        return x
    for g in G:
        s = aa.soporte(g)
        for x in s[1:]:
            padre[raiz(x)] = raiz(s[0])
    grupos = {}
    for g in G:
        grupos.setdefault(raiz(aa.soporte(g)[0]), []).append(g)
    res = []
    for gs in grupos.values():
        vs = sorted({j for g in gs for j in aa.soporte(g)})
        res.append(([tuple(g[j] for j in vs) for g in gs], len(vs)))
    return res


def espacio_log10(G, n):
    """log10 del número de candidatos M de la Proposición 5.4, prod_j (|E_j| + 1)."""
    return sum(math.log10(len({g[j] for g in G if g[j] > 0}) + 1) for j in range(n))


def prop_algoritmo(G, n, limite=None, sin_maximalidad=False):
    """Devuelve (no_simple, decidido_por_el_teorema_suficiente, M_examinados).  Agotado si pasa del límite."""
    t0 = time.time()
    CONT.k = 0
    comps = componentes(G, n)
    if not cb.dominados(G):                    # Teorema 3.6, en tiempo lineal
        return False, True, 0
    for Gi, ni in comps:
        if not cb.dominados(Gi):
            continue
        resto = None if limite is None else limite - (time.time() - t0)
        if resto is not None and resto <= 0:
            raise aa.Agotado()
        if aa.no_simple_dominantes(Gi, ni, sin_maximalidad=sin_maximalidad, limite=resto):
            return True, False, CONT.k
    return False, False, CONT.k


# ------------------------------------------------------------------------------------------ Frobby y Macaulay2 con soportes
def frobby_soportes(G, n, limite):
    """(componentes, soportes distintos, segundos de reloj) de `frobby irrdecom -encode`; None si pasa del límite."""
    txt = 'vars %s;\n[\n%s\n];\n' % (', '.join('x%d' % (i + 1) for i in range(n)),
                                       ',\n'.join('*'.join('x%d^%d' % (i + 1, a) for i, a in enumerate(g) if a) for g in G))
    t = time.time()
    try:
        r = subprocess.run(['frobby', 'irrdecom', '-encode'], input=txt, capture_output=True, text=True, timeout=limite)
    except subprocess.TimeoutExpired:
        return None
    dt = time.time() - t
    if r.returncode != 0:
        return None
    cuerpo = r.stdout.split('[', 1)[1].rsplit(']', 1)[0]
    mons = [m.strip() for m in cuerpo.split(',') if m.strip()]
    sops = [frozenset(int(i) for i in re.findall(r'x(\d+)', m)) for m in mons]
    return len(mons), len(set(sops)), dt


def m2_soportes(G, n, limite):
    """(componentes, soportes distintos, cpuTime de irreducibleDecomposition) en Macaulay2; None si pasa del límite."""
    gens = ', '.join('*'.join('x_%d^%d' % (i + 1, a) for i, a in enumerate(g) if a) for g in G)
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, 't.m2')
        open(f, 'w').write(
            'R = QQ[x_1..x_%d]; I = monomialIdeal(%s);\n'
            't0 = cpuTime(); L = irreducibleDecomposition I; t1 = cpuTime();\n'
            'S = apply(L, J -> sort apply(first entries gens J, m -> index((support m)#0)));\n'
            'print("COMP " | toString(#L) | " SOP " | toString(#(unique S)) | " T " | toString(t1-t0));\n' % (n, gens))
        try:
            r = subprocess.run([cb.M2, '--script', f], capture_output=True, text=True, timeout=limite)
        except subprocess.TimeoutExpired:
            return None
    m = re.search(r'COMP (\d+) SOP (\d+) T ([0-9.e-]+)', r.stdout)
    return (int(m.group(1)), int(m.group(2)), float(m.group(3))) if m else None


# ------------------------------------------------------------------------------------------ auxiliares
def mediana_con_limite(xs):
    """Mediana de R valores; None = pasó del límite (cuenta como +inf)."""
    ys = sorted(x if x is not None else float('inf') for x in xs)
    return ys[len(ys) // 2]


def celda(xs, corrio):
    if not corrio:
        return '-'
    m = mediana_con_limite(xs)
    return ('> %d' % LIM) if m == float('inf') else ('%.3f' % m)


def med(xs):
    xs = sorted(xs)
    return xs[len(xs) // 2] if xs else None


def falla(s):
    di('FALLA: ' + s)
    sys.exit(1)


# ------------------------------------------------------------------------------------------ principal
def main():
    t0 = time.time()
    # 1. Cotejo en anticadenas pequeñas de las tres familias, y control negativo.
    rng = random.Random(20261127)
    N1 = 600 if not RAPIDO else 150
    nosimp = suf = malo = 0
    for k in range(N1):
        n = rng.randint(3, 7)
        fam = FAMILIAS[k % 3]
        m = min(fam[1](n), n * (n - 1) // 2)
        G, _ = grafica_ciclos(rng, n, m)
        a, s, _ = prop_algoritmo(G, n)
        b, _ = aa.no_simple_cubiertas(G, n)
        if a != b:
            falla('Proposición 5.4 y las cubiertas maximales difieren en %r' % (G,))
        nosimp += b
        suf += s
        malo += prop_algoritmo(G, n, sin_maximalidad=True)[0] != b
    di('[1] Proposición 5.4 (con Lema 5.3 y Teorema 3.6) = cubiertas maximales (A) en %d anticadenas de '
       'las familias F1, F2, F3 (n de 3 a 7); no simples: %d; decididas por Teorema 3.6: %d' % (N1, nosimp, suf))
    di('[2] control negativo: Proposición 5.4 sin la comprobación de maximalidad discrepa de (A) en %d de %d' % (malo, N1))
    if malo == 0:
        falla('el control negativo no detectó nada')

    # 2. Tiempos.
    di('[3] tiempos (s; mediana de %d gráficas conexas al azar por n, una instancia que pasa del límite cuenta como > %d): '
       'un generador por arista, exponentes en {1,2,3}, lazo x_j^4 con probabilidad 1/2; Python %s, Macaulay2 (cpuTime), '
       'Frobby (irrdecom -encode, reloj)' % (R, LIM, sys.version.split()[0]))
    for nombre, aristas_de, semilla in FAMILIAS:
        r3 = random.Random(semilla)
        di('Familia %s' % nombre)
        di('  n | aristas | gen. | comp. | no simples | Teorema 3.6 | Proposición 5.4 | M examinados (terminadas) | '
           'log10 candidatos | cubiertas (A) | Macaulay2 | Frobby')
        vivo = {'P': True, 'A': True, 'M2': True, 'F': True}
        for n in NS:
            corrio = dict(vivo)
            t = {k: [] for k in vivo}
            gens, comps, nosimp, suf, Ms, esp, nar, ndec = [], [], 0, 0, [], [], 0, 0
            for _ in range(R):
                G, nar = grafica_ciclos(r3, n, aristas_de(n))
                gens.append(len(G))
                esp.append(espacio_log10(G, n))
                resp, ncs = {}, {}
                if corrio['P']:
                    s = time.time()
                    try:
                        a, d, k = prop_algoritmo(G, n, limite=LIM)
                        t['P'].append(time.time() - s)
                        resp['P'] = a
                        suf += d
                        Ms.append(k)
                    except aa.Agotado:
                        t['P'].append(None)
                        vivo['P'] = False
                if corrio['A']:
                    s = time.time()
                    try:
                        a, nc = aa.no_simple_cubiertas(G, n, LIM)
                        t['A'].append(time.time() - s)
                        resp['A'], ncs['A'] = a, nc
                    except aa.Agotado:
                        t['A'].append(None)
                        vivo['A'] = False
                if corrio['M2']:
                    x = m2_soportes(G, n, LIM)
                    if x is None or x[2] > LIM:
                        t['M2'].append(None)
                        vivo['M2'] = False
                    else:
                        t['M2'].append(x[2])
                        resp['M2'], ncs['M2'] = x[1] < x[0], x[0]
                if corrio['F']:
                    x = frobby_soportes(G, n, LIM)
                    if x is None:
                        t['F'].append(None)
                        vivo['F'] = False
                    else:
                        t['F'].append(x[2])
                        resp['F'], ncs['F'] = x[1] < x[0], x[0]
                if len(set(resp.values())) > 1:
                    falla('respuestas de simplicidad distintas en %s, n=%d: %r; G=%r' % (nombre, n, resp, G))
                if len(set(ncs.values())) > 1:
                    falla('números de componentes distintos en %s, n=%d: %r' % (nombre, n, ncs))
                if not resp:
                    di('  (aviso: ningún método terminó una instancia con n=%d)' % n)
                else:
                    nosimp += list(resp.values())[0]
                    ndec += 1
                if ncs:
                    comps.append(list(ncs.values())[0])
            nterm = len(Ms)
            di('  %d | %d | %d | %s | %s | %d/%d | %s | %s | %.1f | %s | %s | %s' % (
                n, nar, med(gens), str(med(comps)) + ('' if len(comps) == R else ' (%d/%d)' % (len(comps), R)) if comps else '-',
                ('%d/%d' % (nosimp, ndec)) if ndec else '-', suf, R,
                celda(t['P'], corrio['P']),
                ('%d (%d/%d)' % (med(Ms), nterm, R)) if Ms else '-', med(esp),
                celda(t['A'], corrio['A']), celda(t['M2'], corrio['M2']), celda(t['F'], corrio['F'])))
            di('    tiempos por instancia: ' + '; '.join(
                '%s=[%s]' % (k, ', '.join('>%d' % LIM if x is None else '%.3f' % x for x in t[k])) for k in t if corrio[k]))
    di('Tiempo total: %.0f s' % (time.time() - t0))
    di('EXITO')


if __name__ == '__main__':
    main()
