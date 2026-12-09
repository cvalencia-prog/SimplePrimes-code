# -*- coding: utf-8 -*-
# ciclos_simples.py -- gráficas soporte con ciclos e ideales simples (sección 5.3).
# Sigue a ciclos.py, donde todas las instancias del modelo de la Tabla 2 (con lazos x_j^4) resultaron no simples.
# Qué se mide:
#   (Q1) con qué frecuencia es simple un ideal al azar con gráfica soporte con ciclos, y con qué frecuencia lo certifica ya el
#        Teorema 3.6 (ningún generador dominado implica simple, en tiempo lineal), en modelos que sí producen ideales
#        simples;
#   (Q2) cuánto tarda la Proposición 5.4 (tras el Lema 5.3 y la prueba del Teorema 3.6) en instancias
#        simples que el Teorema 3.6 no certifica (algún generador dominado): es su peor caso, porque recorre todos los
#        vectores M.
# Se reusan grafica_ciclos (sus parámetros w y lazos dan los modelos de aquí), componentes, espacio_log10, prop_algoritmo (con
#   el contador de vectores M que ciclos.py instala en algoritmos.py), frobby_soportes, m2_soportes y mediana_con_limite de
#   ciclos.py; no_simple_cubiertas y Agotado de algoritmos.py; dominados de cubiertas.py.
# Piloto (con el que se eligieron los modelos; se reproduce con --piloto): solo Frobby, 40 instancias por celda, n = 8, 12,
#   16, semilla 777 + n, familias F1, F2, F3, sin lazos, exponentes de las aristas uniformes en {1,...,w}:
#     M1 (w=3): simples F1 14, 4, 2 de 40; F2 1, 0, 0; F3 26, 14, 13.
#     M2 (w=5): simples F1 6, 0, 0;          F2 0, 0, 0; F3 15, 5, 4.
#     M3 (w=2): simples F1 19, 23, 14;       F2 8, 0, 1; F3 34, 26, 23.
#     M4 (w=8): simples F1 1, 0, 0;          F2 0, 0, 0; F3 10, 5, 4.
#   Un rango de exponentes mayor produce menos ideales simples; se eligen M1 y M3 para la corrida principal.
# Modelo al azar: las familias de ciclos.py (árbol recursivo al azar más aristas al azar hasta F1: n + n//4, F2: 2n,
#   F3: n aristas); un generador por arista, sin lazos, con exponentes uniformes en {1,2,3} (M1) o en {1,2} (M3).
#   (Q1) n en NS = {8, 12, 16, 20, 24, 32}, N1 = 50 instancias por modelo, familia y n, semilla fija; solo Frobby: fracción
#        simple y fracción sin generadores dominados (certificada por el Teorema 3.6).
#   (Q2) por modelo y familia, muestreo con rechazo (semilla fija): se toman las primeras R = 5 instancias simples (según
#        Frobby) con al menos un generador dominado, con a lo más CAP = 2000 sorteos por n (un sorteo sin dominados se
#        descarta antes de llamar a Frobby); se miden la Proposición 5.4, las cubiertas (A), Macaulay2 y Frobby.
# Criterio de poda, fijado antes de calcular: LIM = 60 s por instancia y método, con la regla de ciclos.py (un método deja de
#   correrse para los n mayores en cuanto una instancia pasa del límite), y dos recortes por tiempo: (i) dentro de una celda,
#   en cuanto la mediana ya es > LIM (pasaron del límite la mitad o más, redondeando hacia arriba, de las instancias de la
#   celda), las instancias que faltan ya no se corren con ese método; (ii) una familia se detiene en el primer n en que la
#   Proposición 5.4 ya no se corre (Q2 es sobre ella), o cuando solo queda Frobby, o cuando el muestreo llega a CAP.
# Cotejos: (1) la Proposición 5.4 coincide con las cubiertas (A) en 600 anticadenas pequeñas de los modelos M1 y M3
#   (n de 3 a 7); (2) en cada instancia de Q2, las respuestas de simplicidad de los métodos que terminan coinciden y son
#   «simple», y el número de componentes de (A), Macaulay2 y Frobby coincide; (3) en Q1 y Q2, toda instancia sin generadores
#   dominados es simple según Frobby (Teorema 3.6); (4) en cada instancia simple y conexa de Q2 que la
#   Proposición 5.4 termina, los vectores M examinados son exactamente prod_j (|E_j|+1) (recorrió todo el espacio).
#   Si algo falla, FALLA.
# Control negativo: la Proposición 5.4 sin la comprobación de maximalidad (sin_maximalidad=True) debe discrepar de (A) en
#   alguna anticadena del cotejo (1).
# Requiere Macaulay2 (M2) y Frobby (frobby) en el PATH.
# Uso: python3 ciclos_simples.py [--rapido | --piloto]   (--rapido: n en {8, 12}, dos instancias en Q2 y cinco por celda en
#   Q1; --piloto: solo el piloto; termina en EXITO o FALLA).
import math, random, sys, time
import cubiertas as cb
import algoritmos as aa
import ciclos as ac

RAPIDO = '--rapido' in sys.argv
PILOTO = '--piloto' in sys.argv
NS = [8, 12, 16, 20, 24, 32] if not RAPIDO else [8, 12]
R = 5 if not RAPIDO else 2
N1 = 50 if not RAPIDO else 5
N600 = 600 if not RAPIDO else 150
CAP = 2000 if not RAPIDO else 500
LIM = ac.LIM
MODELOS = [('M1', 3), ('M3', 2)]
FAMILIAS = [('F1', lambda n: n + n // 4), ('F2', lambda n: 2 * n), ('F3', lambda n: n)]


def di(s):
    print(s, flush=True)


def falla(s):
    di('FALLA: ' + s)
    sys.exit(1)


def instancia(rng, n, m, w):
    """Modelo sin lazos, exponentes uniformes en {1,...,w}: grafica_ciclos de ciclos.py con lazos=0."""
    return ac.grafica_ciclos(rng, n, m, w=w, lazos=0)


def es_simple_frobby(G, n):
    x = ac.frobby_soportes(G, n, LIM)
    if x is None:
        return None, None
    return x[1] == x[0], x


def med(xs):
    xs = sorted(xs)
    return xs[len(xs) // 2] if xs else None


def piloto():
    di('[piloto] solo Frobby, 40 instancias por celda, semilla 777 + n, sin lazos')
    for mod, w in [('M1', 3), ('M2', 5), ('M3', 2), ('M4', 8)]:
        for fam, ar in FAMILIAS:
            for n in (8, 12, 16):
                rng = random.Random(777 + n)
                simp = cert = dsimp = 0
                for _ in range(40):
                    G, _ = instancia(rng, n, ar(n), w)
                    s, _ = es_simple_frobby(G, n)
                    d = bool(cb.dominados(G))
                    simp += s
                    cert += s and not d
                    dsimp += s and d
                di('  %s (w=%d) %s n=%d: simples %d/40, certificadas por Teorema 3.6 %d, simples con dominado %d'
                   % (mod, w, fam, n, simp, cert, dsimp))


def cotejo_pequenas():
    rng = random.Random(20261130)
    simp = suf = malo = 0
    for k in range(N600):
        n = rng.randint(3, 7)
        mod, w = MODELOS[k % 2]
        fam = FAMILIAS[(k // 2) % 3]
        m = min(fam[1](n), n * (n - 1) // 2)
        G, _ = instancia(rng, n, m, w)
        a, s, _ = ac.prop_algoritmo(G, n)
        b, _ = aa.no_simple_cubiertas(G, n)
        if a != b:
            falla('Proposición 5.4 y las cubiertas maximales difieren en %r' % (G,))
        if s and b:
            falla('Teorema 3.6 certificó una no simple: %r' % (G,))
        simp += not b
        suf += s
        malo += ac.prop_algoritmo(G, n, sin_maximalidad=True)[0] != b
    di('[1] Proposición 5.4 (con Lema 5.3 y Teorema 3.6) = cubiertas maximales (A) en %d anticadenas de '
       'los modelos M1 y M3 (familias F1, F2, F3; n de 3 a 7); simples: %d; certificadas por Teorema 3.6: %d'
       % (N600, simp, suf))
    di('[2] control negativo: Proposición 5.4 sin la comprobación de maximalidad discrepa de (A) en %d de %d' % (malo, N600))
    if malo == 0:
        falla('el control negativo no detectó nada')


def q1():
    di('[3] (Q1) fracción simple y fracción certificada por Teorema 3.6 (sin generadores dominados); %d instancias por '
       'celda, solo Frobby' % N1)
    for im, (mod, w) in enumerate(MODELOS):
        for jf, (fam, ar) in enumerate(FAMILIAS):
            di('Modelo %s (exponentes en {1,...,%d}, sin lazos), familia %s' % (mod, w, fam))
            di('  n | aristas | gen. | simples | certificadas por Teorema 3.6 | simples con dominado | '
               'certificadas/simples | comp. (mediana) | Frobby (mediana, s)')
            for n in NS:
                rng = random.Random(20261200 + 1000 * im + 100 * jf + n)
                simp = cert = 0
                gens, comps, tf = [], [], []
                nar = 0
                for _ in range(N1):
                    G, nar = instancia(rng, n, ar(n), w)
                    s, x = es_simple_frobby(G, n)
                    if s is None:
                        falla('Frobby pasó del límite en Q1 (%s %s n=%d)' % (mod, fam, n))
                    d = bool(cb.dominados(G))
                    if not d and not s:
                        falla('Teorema 3.6: sin dominados pero no simple según Frobby: %r' % (G,))
                    simp += s
                    cert += not d
                    gens.append(len(G))
                    comps.append(x[0])
                    tf.append(x[2])
                di('  %d | %d | %d | %d/%d | %d/%d | %d/%d | %s | %d | %.3f' % (
                    n, nar, med(gens), simp, N1, cert, N1, simp - cert, N1,
                    ('%d/%d' % (cert, simp)) if simp else '-', med(comps), med(tf)))


def muestrear(rng, n, m, w):
    """Primeras R instancias simples con algún generador dominado; devuelve (lista, sorteos)."""
    res, k = [], 0
    while len(res) < R and k < CAP:
        k += 1
        G, nar = instancia(rng, n, m, w)
        if not cb.dominados(G):
            continue
        s, _ = es_simple_frobby(G, n)
        if s:
            res.append((G, nar))
    return res, k


def celda(xs, corrio):
    if not corrio or not xs:
        return '-'
    m = ac.mediana_con_limite(xs)
    return ('> %d' % LIM) if m == float('inf') else ('%.3f' % m)


def q2():
    di('[4] (Q2) tiempos (s) en instancias simples con algún generador dominado (Teorema 3.6 no las certifica); mediana '
       'de las instancias de la celda, una que pasa del límite cuenta como > %d; Python %s, Macaulay2 (cpuTime), '
       'Frobby (irrdecom -encode, reloj); muestreo con rechazo, a lo más %d sorteos por n' % (
           LIM, sys.version.split()[0], CAP))
    for im, (mod, w) in enumerate(MODELOS):
        for jf, (fam, ar) in enumerate(FAMILIAS):
            rng = random.Random(20261300 + 100 * im + jf)
            di('Modelo %s (exponentes en {1,...,%d}, sin lazos), familia %s' % (mod, w, fam))
            di('  n | aristas | sorteos | inst. | gen. | comp. | Proposición 5.4 | M examinados (terminadas) | '
               'log10 candidatos | cubiertas (A) | Macaulay2 | Frobby')
            vivo = {'P': True, 'A': True, 'M2': True, 'F': True}
            for n in NS:
                insts, sorteos = muestrear(rng, n, ar(n), w)
                if not insts:
                    di('  %d | %d | %d (tope) | 0 | - | - | - | - | - | - | - | -' % (n, ar(n), sorteos))
                    di('    el muestreo llegó al tope sin ninguna instancia: se detiene la familia')
                    break
                k = len(insts)
                umbral = k - k // 2          # pasan del límite al menos estas => la mediana es > LIM
                corrio = dict(vivo)
                t = {x: [] for x in vivo}
                excedidas = {x: 0 for x in vivo}
                gens, comps, Ms, esp = [], [], [], []
                for G, nar in insts:
                    gens.append(len(G))
                    e = ac.espacio_log10(G, n)
                    esp.append(e)
                    resp, ncs = {}, {}
                    if corrio['P'] and excedidas['P'] < umbral:
                        s = time.time()
                        try:
                            a, d, cM = ac.prop_algoritmo(G, n, limite=LIM)
                            t['P'].append(time.time() - s)
                            resp['P'] = a
                            if d:
                                falla('Teorema 3.6 certificó una instancia con generador dominado')
                            Ms.append(cM)
                            total = 1
                            for j in range(n):
                                total *= len({g[j] for g in G if g[j] > 0}) + 1
                            if len(ac.componentes(G, n)) == 1 and cM != total:
                                falla('Proposición 5.4 no recorrió todo el espacio: %d de %d' % (cM, total))
                        except aa.Agotado:
                            t['P'].append(None)
                            excedidas['P'] += 1
                            vivo['P'] = False
                    if corrio['A'] and excedidas['A'] < umbral:
                        s = time.time()
                        try:
                            a, nc = aa.no_simple_cubiertas(G, n, LIM)
                            t['A'].append(time.time() - s)
                            resp['A'], ncs['A'] = a, nc
                        except aa.Agotado:
                            t['A'].append(None)
                            excedidas['A'] += 1
                            vivo['A'] = False
                    if corrio['M2'] and excedidas['M2'] < umbral:
                        x = ac.m2_soportes(G, n, LIM)
                        if x is None or x[2] > LIM:
                            t['M2'].append(None)
                            excedidas['M2'] += 1
                            vivo['M2'] = False
                        else:
                            t['M2'].append(x[2])
                            resp['M2'], ncs['M2'] = x[1] < x[0], x[0]
                    if corrio['F'] and excedidas['F'] < umbral:
                        x = ac.frobby_soportes(G, n, LIM)
                        if x is None:
                            t['F'].append(None)
                            excedidas['F'] += 1
                            vivo['F'] = False
                        else:
                            t['F'].append(x[2])
                            resp['F'], ncs['F'] = x[1] < x[0], x[0]
                    if any(resp.values()):
                        falla('un método dice «no simple» en una instancia simple (%s %s n=%d): %r; G=%r' % (
                            mod, fam, n, resp, G))
                    if len(set(ncs.values())) > 1:
                        falla('números de componentes distintos en %s %s n=%d: %r' % (mod, fam, n, ncs))
                    if ncs:
                        comps.append(list(ncs.values())[0])
                # celdas: las instancias no corridas por el recorte (i) cuentan como > LIM en la mediana
                for x in t:
                    if corrio[x] and excedidas[x] >= umbral:
                        t[x] += [None] * (k - len(t[x]))
                di('  %d | %d | %d%s | %d | %d | %s | %s | %s | %.1f | %s | %s | %s' % (
                    n, insts[0][1], sorteos, ' (tope)' if k < R else '', k, med(gens),
                    med(comps) if comps else '-', celda(t['P'], corrio['P']),
                    ('%d (%d/%d)' % (med(Ms), len(Ms), k)) if Ms else '-', med(esp),
                    celda(t['A'], corrio['A']), celda(t['M2'], corrio['M2']), celda(t['F'], corrio['F'])))
                di('    tiempos por instancia: ' + '; '.join(
                    '%s=[%s]' % (x, ', '.join('>%d' % LIM if y is None else '%.3f' % y for y in t[x])) for x in t if corrio[x]))
                di('    log10 candidatos por instancia: [%s]' % ', '.join('%.2f' % e for e in esp))
                if k < R:
                    di('    el muestreo llegó al tope con %d de %d instancias: se detiene la familia' % (k, R))
                    break
                if not vivo['P']:
                    di('    Proposición 5.4 ya no se corre para n mayores: se detiene la familia (recorte (ii))')
                    break
                if not (vivo['P'] or vivo['A'] or vivo['M2']):
                    di('    solo queda Frobby: se detiene la familia')
                    break


def main():
    t0 = time.time()
    if PILOTO:
        piloto()
        di('Tiempo total: %.0f s' % (time.time() - t0))
        di('EXITO')
        return
    cotejo_pequenas()
    q1()
    di('Tiempo hasta aquí: %.0f s' % (time.time() - t0))
    q2()
    di('Tiempo total: %.0f s' % (time.time() - t0))
    di('EXITO')


if __name__ == '__main__':
    main()
