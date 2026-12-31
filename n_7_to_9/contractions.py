"""Complete contractions of G and copies of the fully symmetric tensor F, integers only (see PROOF.md, Section 3).
Vertex 0 is G (four legs, two per side), vertices 1, 2, ... are copies of F.
Rules: F(I) = I, a free loop is m, loops at G stay. A row is a dict {canonical graph: integer}."""
import itertools, functools, sys
from math import factorial
from collections import Counter
sys.dont_write_bytecode = True

# ---------------------------------------------------------------- monomials of one side
def monomials(p, sphere, kmax):
    """[k,P,E]: vertex 0 has 2 legs, vertices 1..k have 4 legs, -1 is a fresh copy of x (sphere only)."""
    out = set()
    for k in range(kmax + 1):
        legs = [2] + [4] * k
        ext = list(range(k + 1)) + ([-1] if sphere else [])
        for P in itertools.product(ext, repeat=p):
            left = legs[:]
            for q in P:
                if q >= 0: left[q] -= 1
            if min(left) < 0: continue
            pairs = [(i, j) for i in range(k + 1) for j in range(i, k + 1) if not (i == j > 0)]
            def rec(t, left, acc):
                if t == len(pairs):
                    if sphere:
                        E = sorted(acc + [(-1, v) for v in range(k + 1) for _ in range(left[v])]); yield E
                    elif not any(left): yield sorted(acc)
                    return
                i, j = pairs[t]; c = 0; l = left[:]
                while True:
                    yield from rec(t + 1, l, acc + [(i, j)] * c)
                    l = l[:]; l[i] -= 1; l[j] -= 1; c += 1
                    if min(l) < 0: break
            for E in rec(0, left, []):
                best = None
                for s in itertools.permutations(range(1, k + 1)):
                    m = {-1: -1, 0: 0, **{i + 1: s[i] for i in range(k)}}
                    c = (tuple(m[q] for q in P), tuple(sorted(tuple(sorted((m[a], m[b]))) for a, b in E)))
                    if best is None or c < best: best = c
                out.add((k,) + best)
    return sorted(out)

# ---------------------------------------------------------------- closed graphs
def reduce_graph(edges, nF):
    """edges between 0..nF (loops allowed).  Remove F loops with F(I)=I.  -> (canonical key, power of m)"""
    adj = [[0] * (nF + 1) for _ in range(nF + 1)]          # adj[i][i] = number of loops
    for a, b in edges:
        if a == b: adj[a][a] += 1
        else: adj[a][b] += 1; adj[b][a] += 1
    alive = set(range(1, nF + 1)); pw = 0; todo = True
    while todo:
        todo = False
        for v in list(alive):
            if adj[v][v] == 0: continue
            if adj[v][v] == 2: pw += 1                      # F(I)=I, trace I = m
            else:
                nb = [u for u in range(nF + 1) if u != v for _ in range(adj[v][u])]
                assert len(nb) == 2
                a, b = nb
                if a == b: adj[a][a] += 1
                else: adj[a][b] += 1; adj[b][a] += 1
            for u in range(nF + 1): adj[u][v] = adj[v][u] = 0
            alive.discard(v); todo = True
    vs = sorted(alive)
    return canon(tuple(tuple(adj[a][b] for b in [0] + vs) for a in [0] + vs)), pw
@functools.lru_cache(None)
def canon(A):
    n = len(A); best = None
    # invariant-refined search over orderings of the F vertices
    sig = lambda i: (A[i][i], A[0][i], tuple(sorted(A[i][1:])))
    groups = {}
    for i in range(1, n): groups.setdefault(sig(i), []).append(i)
    ks = sorted(groups)
    for pr in itertools.product(*[itertools.permutations(groups[k]) for k in ks]):
        o = [0] + [i for g in pr for i in g]
        c = tuple(A[o[i]][o[j]] for i in range(n) for j in range(i, n))
        if best is None or c < best: best = c
    return best
def key_from_matrix(M, n):
    """row-major adjacency with a loop counted twice on the diagonal"""
    A = [[M[i * n + j] for j in range(n)] for i in range(n)]
    for i in range(n): assert A[i][i] % 2 == 0 and sum(A[i]) == 4; A[i][i] //= 2
    return canon(tuple(map(tuple, A)))

# ---------------------------------------------------------------- pairings of the x legs
@functools.lru_cache(None)
def dfact(n): return 1 if n <= 0 else n * dfact(n - 2)
@functools.lru_cache(None)
def closings(h):
    """all ways to pair sum(h) legs, h_i at vertex i : list of (edges, multiplicity)"""
    n = len(h); res = []
    def rec(i, left, edges, den):
        if i == n:
            res.append((tuple(edges), den)); return
        for l in range(left[i] // 2 + 1):
            r = left[i] - 2 * l
            def spread(j, r, left2, e, den2):
                if j == n:
                    if r == 0: rec(i + 1, left2, e, den2)
                    return
                for c in range(min(r, left2[j]) + 1):
                    l3 = list(left2); l3[j] -= c
                    spread(j + 1, r - c, l3, e + [(i, j)] * c, den2 * factorial(c))
            spread(i + 1, r, list(left), edges + [(i, i)] * l, den * 2 ** l * factorial(l))
    rec(0, list(h), [], 1)
    num = 1
    for a in h: num *= factorial(a)
    out = []
    for e, den in res:
        assert num % den == 0; out.append((e, num // den))
    assert sum(c for _, c in out) == dfact(sum(h) - 1)
    return out

def shift(v, k): return v + k if v > 0 else v
def sphere_pair(X, Y, D):
    """E_{|x|=1} F(x,x,y_X,y_Y) times prod_{i<D}(m+2i) : {key: {(power of m, d): integer}}, d = half number of x legs"""
    (k, P, E), (l, Q, L) = X, Y
    c = k + l + 1                                             # centre F vertex
    edges = []; h = [0] * (c + 1); h[c] = 2
    for a, b in list(E) + [(shift(a, k), shift(b, k)) for a, b in L]:
        if a == -1: h[b] += 1
        elif b == -1: h[a] += 1
        else: edges.append((a, b))
    for q in (P[0], shift(Q[0], k)):
        if q == -1: h[c] += 1
        else: edges.append((q, c))
    if sum(h) % 2: return {}
    out = Counter(); d = sum(h) // 2
    for e, mult in closings(tuple(h)):
        key, pw = reduce_graph(edges + list(e), c)
        out[key, pw, d] += mult
    return out
def sphere_value(poly, m, D):
    r = Counter()
    for (key, pw, d), c in poly.items():
        f = m ** pw
        for i in range(d, D): f *= m + 2 * i
        r[key] += c * f
    return r

# ---------------------------------------------------------------- matrix tests; P may contain -2,-2 / -3,-3 (delta)
def wire(X, Y, mode):
    """mode N: <U,U'>, S: <U,U'^T>, T: tr U tr U', J: B(U,U').  auxiliary legs 2.. are joined in order. -> (key, power)"""
    (k, P, E), (l, Q, L) = X, Y; p = len(P); nF = k + l
    edges = list(E) + [(shift(a, k), shift(b, k)) for a, b in L]
    port = {}                                                 # port -> list of partners (vertex or port)
    def add(a, b): port.setdefault(a, []).append(b); port.setdefault(b, []).append(a) if isinstance(b, tuple) else None
    for side, S in ((0, P), (1, tuple(shift(q, k) for q in Q))):
        seen = {}
        for a, q in enumerate(S):
            me = (side, a)
            if q >= 0: port.setdefault(me, []).append(q)
            elif q in seen: port.setdefault(me, []).append(seen[q]); port.setdefault(seen[q], []).append(me)
            else: seen[q] = me
    def tie(a, b): port.setdefault(a, []).append(b); port.setdefault(b, []).append(a)
    for a in range(2, p): tie((0, a), (1, a))
    if mode == 'N': tie((0, 0), (1, 0)); tie((0, 1), (1, 1))
    elif mode == 'S': tie((0, 0), (1, 1)); tie((0, 1), (1, 0))
    elif mode == 'T': tie((0, 0), (0, 1)); tie((1, 0), (1, 1))
    else:
        nF += 1
        for s in ((0, 0), (0, 1), (1, 0), (1, 1)): port.setdefault(s, []).append(nF)
    loops = 0; done = set()
    for a in port: assert len(port[a]) == 2
    # walk paths of degree-two ports
    for a in port:
        if a in done or not any(not isinstance(b, tuple) for b in port[a]): continue
        i = next(i for i, b in enumerate(port[a]) if not isinstance(b, tuple)); start = port[a][i]; prev = None; cur = a; nxt = port[a][1 - i]; done.add(a)
        while isinstance(nxt, tuple):
            q = nxt; done.add(q); nb = port[q][:]; nb.remove(cur); cur, nxt = q, nb[0]
        edges.append((start, nxt))
    for a in port:
        if a in done: continue
        loops += 1; cur = a; prev = None; done.add(a); nxt = port[a][0]
        while nxt != a:
            done.add(nxt); nb = port[nxt][:]; nb.remove(cur); cur, nxt = nxt, nb[0]
    key, pw = reduce_graph(edges, nF)
    return key, pw + loops
def ports(p, kmax=2):
    """plain p-leg tensors, then one delta {0,h}, then two deltas {0,h},{1,l}, h<l"""
    T = [(k, P, E) for k, P, E in monomials(p, False, kmax)]
    for h in range(2, p):
        for k, Q, E in monomials(p - 2, False, kmax):
            q = iter(Q); T.append((k, tuple(-2 if a in (0, h) else next(q) for a in range(p)), E))
    if p >= 4:
        for h, l in itertools.combinations(range(2, p), 2):
            for k, Q, E in monomials(p - 4, False, kmax):
                q = iter(Q); T.append((k, tuple(-2 if a in (0, h) else -3 if a in (1, l) else next(q) for a in range(p)), E))
    return T
def matrix_value(X, Y, m, a, b, kind, symmetric):
    r = Counter(); g = lambda md: wire(X, Y, md)
    def put(kp, c): r[kp[0]] += c * m ** kp[1]
    if symmetric:
        if kind == 'upper': put(g('N'), 1); put(g('S'), 1); put(g('J'), -2)
        else: put(g('N'), m * a); put(g('S'), m * a); put(g('T'), -2 * (a + b)); put(g('J'), 2 * m * b)
    else:
        if kind == 'upper': put(g('N'), 1); put(g('J'), -1)
        else: put(g('N'), m * a); put(g('T'), -(a + b)); put(g('J'), m * b)
    return r
