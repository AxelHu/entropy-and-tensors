#!/usr/bin/env python3
"""Independent finite checks for the replica and sign bounds.

Python 3.10+, standard library. Bit columns, integer Smith reduction,
Walsh bundles and Gaussian integer sums; no numerical LU optimization.
The tiny-instance checks sometimes enumerate all rows, unlike the
polynomial-time construction in the paper.
"""
from collections import Counter
from itertools import combinations, product


def bit(x, y):
    return (x & y).bit_count() & 1


def bits(x):
    while x:
        y = x & -x
        yield y
        x ^= y


def echelon(rows):
    piv = {}
    for z in rows:
        while z:
            i = z.bit_length() - 1
            if i not in piv:
                piv[i] = z
                break
            z ^= piv[i]
    return piv


def kernel(rows, n):
    p = echelon(rows)
    ans = []
    for j in range(n):
        if j in p:
            continue
        z = 1 << j
        for i in sorted(p):
            if bit(z, p[i]):
                z |= 1 << i
        ans.append(z)
    return ans


def gauss(basis, q):
    """Sum i^q on the span, with q a Z/4-valued quadratic."""
    def pol(v, w):
        e = (q(v ^ w) - q(v) - q(w)) % 4
        assert not e & 1
        return e >> 1

    s, t = 1, 0
    while basis:
        u = next((v for v in basis if q(v) & 1), None)
        if u is not None:
            h = 2 - q(u)
            s, t = s - h*t, t + h*s
            basis = [v ^ (pol(u, v)*u) for v in basis if v != u]
        else:
            u, *rest = basis
            v = next((w for w in rest if pol(u, w)), None)
            if v is None:
                if q(u):
                    return 0, 0
                s, t = s*2, t*2
                basis = rest
            else:
                f = -2 if q(u) and q(v) else 2
                s, t = s*f, t*f
                basis = [w ^ (pol(u, w)*v) ^ (pol(v, w)*u) for w in rest if w != v]
    return s, t


def raw_moment(dim, wires, phase):
    """Unnormalized: returns real and imaginary parts and the nullity."""
    copies = len(wires[0][1])
    eqs = []
    for col, perm in wires:
        assert sorted(perm) == list(range(copies))
        for a, b in enumerate(perm):
            eqs.append((col << (a*dim)) ^ (col << ((copies+b)*dim)))
    basis = kernel(eqs, 2*copies*dim)
    mask = (1 << dim) - 1

    def q(z):
        return sum((1 if j < copies else -1)*phase((z >> (j*dim)) & mask)
                   for j in range(2*copies)) % 4

    return *gauss(basis, q), len(basis)



def straighten(wires, d):
    """Straighten a delayed-zero witness, preserving a nonzero difference."""
    t, n = len(wires[0][1]), len(wires)
    labels = [c for c, p in wires]
    match = [sorted(tuple(sorted((2*j+1, 2*k))) for j, k in enumerate(p)) for _, p in wires]

    def gap():
        # Even slots (bras) are turned by epsilon; odd slots are kets.
        # Bit zero is the homogenizing variable.
        eqs = []
        sign = 0
        for col, edges in zip(labels, match):
            for a, b in edges:
                u, v = col << (1+a*d), col << (1+b*d)
                if a % 2 == 0:
                    sign ^= u
                    u ^= 1
                if b % 2 == 0:
                    sign ^= v
                    v ^= 1
                eqs.append(u ^ v ^ 1)
                sign ^= u
        base = kernel(eqs, 2*t*d+1)
        ref = next((x for x in base if x & 1), None)
        if ref is None:
            return 0, 0
        free = [x for x in base if not x & 1]
        assert len(free) == len(base)-1
        xcol = sum(1 << (1+j*d) for j in range(2*t))
        def val(active):
            def q(x):
                return 2*(bit(x, sign) ^ (bit(x & (x >> 1), xcol) if active else 0))
            h = q(ref)
            a, b = gauss(free, lambda x: (q(ref ^ x)-h) % 4)
            assert b == 0
            return a if not h else -a
        return val(False), val(True)

    def inter(pair):
        (a, c), (b, d_) = pair
        return a < b < c < d_

    count = 0
    for j, edges in enumerate(match):
        while (cross := next(filter(inter, combinations(edges, 2)), None)):
            (a, c), (b, e) = cross
            rest = [x for x in edges if x not in cross]
            for u, v in [((a, b), (c, e)), ((a, e), (b, c))]:
                edges = match[j] = sorted(rest+[u, v])
                s, z = gap()
                if s != z:
                    break
            else:
                raise AssertionError("smoothings lost the difference")
            count += 1
    assert count <= n*t*(t-1)//2

    # Decode plane matchings to permutations and evaluate via binary ranks.
    out, cycles = [], []
    for c, edges in zip(labels, match):
        perm = [None]*t
        for a, b in edges:
            assert (a ^ b) & 1
            if not a & 1:
                a, b = b, a
            perm[a//2] = b//2
        out.append((c, perm))
        unused = set(perm)
        blocks = []
        while unused:
            j = min(unused)
            p = []
            while j in unused:
                unused.remove(j)
                p.append(j)
                j = perm[j]
            assert p == sorted(p)
            blocks.append(p)
        cycles.append(blocks)

    def via_rank(active):
        stride = d+n
        eqs = []
        for j in range(t):
            for i in range(d):
                f = sum(1 << (d+k) for k, col in enumerate(labels) if col >> i & 1)
                if i < 2 and active:
                    f ^= 1 << (1-i)
                eqs.append(f << (j*stride))
        for k, blocks in enumerate(cycles):
            for p in blocks:
                eqs.append(sum(labels[k] << (i*stride) for i in p))
                eqs.append(sum(1 << (i*stride + d+k) for i in p))
        nullity = t*stride - len(echelon(eqs))
        return nullity + sum(map(len, cycles)) - n*t

    vals = []
    for on in [False, True]:
        m, b, _ = raw_moment(d, out, lambda x: 2*int(on and x & 3 == 3))
        e = via_rank(on)
        assert b == 0 and m == 1 << (e+d*t)
        vals.append(e)
    assert vals[0] != vals[1]
    return count, vals

def delayed(r):
    a = [1 << i for i in range(r)]
    b = [1 << (r+i) for i in range(r)]
    cols = (a + [x+y for x in a for y in b]
            + [x+y+b[0] for x, y in combinations(a, 2)]
            + [3+y for y in b[1:]] + [3+x+y for x, y in combinations(b, 2)])
    assert len(set(cols)) == len(cols) == 2*r*r+r-1
    left, right = [0]+a, b+[(1 << (2*r))-1]
    force = {1: (1, r), 2: (1, 1), 1+b[0]: (2, r), 2+b[0]: (1, 1),
             3+b[0]: (1, r), 3+b[1]: (2, 1), 3+b[0]+b[1]: (2, 1)}
    wires = []
    for c in cols:
        p = [-1]*(r+1)
        if c in force:
            i, j = force[c]
            p[i] = j
        for i, x in enumerate(left):
            if p[i] == -1:
                p[i] = next(j for j, y in enumerate(right)
                            if j not in p and bit(x ^ y, c) == 0)
            assert not bit(x ^ right[p[i]], c)
        wires.append((c, p))
    s, t, nullity = raw_moment(2*r, wires, lambda x: 2*int(x & 3 == 3))
    assert (s, t) == (0, 0) and nullity > 2*r
    if r <= 5:
        print("uncrossed", r, "(smoothings, log moments)", straighten(wires, 2*r))
    return nullity


def smith(matrix, rhs, B):
    """Return a modular obstruction or None, using a row basis first."""
    M = [[*r, y] for r, y in zip(matrix, rhs)]
    m, n = len(M), len(M[0])
    piv = []
    W = [[int(i == j) for j in range(m)] for i in range(m)]
    for k in range(min(m, n-1)):
        cand = [(M[i][j] & -M[i][j], i, j)
                for i in range(k, m) for j in range(k, n-1) if M[i][j]]
        if not cand:
            break
        d, a, b = min(cand)
        M[k], M[a] = M[a], M[k]
        W[k], W[a] = W[a], W[k]
        for r in M:
            r[k], r[b] = r[b], r[k]
        f = pow(M[k][k]//d, -1, B)
        M[k] = [(x*f) % B for x in M[k]]
        W[k] = [(x*f) % B for x in W[k]]
        for i in range(k+1, m):
            f = M[i][k]//d
            if f:
                M[i] = [(x-f*y) % B for x, y in zip(M[i], M[k])]
                W[i] = [(x-f*y) % B for x, y in zip(W[i], W[k])]
        for j in range(k+1, n-1):
            f = M[k][j]//d
            for r in M:
                r[j] = (r[j]-f*r[k]) % B
        piv.append(d)
    for d, v, r in zip(piv+[B]*(m-len(piv)), W, M):
        if r[-1] % d:
            return [x*(B//d) % B for x in v]
    return None


def trade(cols, q):
    """Find a short integral obstruction. Chart encoded on the integers 0..2^d-1."""
    n = len(q)
    assert q[0] == 0 and n & (n-1) == 0
    m = len(cols)
    assert len(set(cols)) == m and all(cols)
    B = 1 << (max(4, 2*m) - 1).bit_length()
    A = [[bit(x, f) for f in cols] for x in range(n)]
    v = smith(A, [B*y//4 for y in q], B)
    if v is None:
        return None
    assert sum(bool(x) for x in v) <= m+1
    r = [0]*m
    c = Counter()
    for x, a in enumerate(v):
        if not a:
            continue
        b = min([a, a-B], key=lambda y: sum((t+y*k)**2 for t, k in zip(r, A[x])))
        c[x] += b
        r = [t+b*k for t, k in zip(r, A[x])]
    c[0] -= sum(c.values())
    assert all(t % B == 0 for t in r)
    r = [t//B for t in r]
    assert 4*sum(t*t for t in r) <= m*(m+1)
    while any(r):
        d = Counter()
        for j, f in enumerate(cols):
            for g in [0]+cols:
                if g != f:
                    d[f ^ g] += r[j]**2
        pool = [0]
        while len(pool) < 2*B:
            v = min(range(n), key=lambda x: sum(w for h, w in d.items() if not bit(h, x)))
            pool += [x ^ v for x in pool]
            d = {h: w for h, w in d.items() if not bit(h, v)}
        energy = sum(t*t for t in r)
        for j, f in enumerate(cols):
            if r[j] and all(f ^ g not in d for g in [0]+cols if f != g):
                for x in pool:
                    c[x] += r[j]*(1-2*bit(f, x))
                r[j] = 0
        assert 4*sum(t*t for t in r) <= energy
    assert sum(c.values()) == 0
    assert sum(abs(t) for t in c.values()) <= 16*m*(m+2)
    assert all(not sum(y*bit(x, j) for x, y in c.items()) for j in cols)
    assert sum(q[x]*y for x, y in c.items()) % 4
    return c


def expand(vs):
    rows = [0]
    for v in vs:
        rows += [x ^ v for x in rows]
    return rows


def chart(L, n):
    """L is a list of X|Z words in group order. Return q and the horizontal code."""
    mask = (1 << n)-1
    piv = {}
    for v in L:
        while v & mask:
            j = (v & mask).bit_length()
            if j not in piv:
                piv[j] = v
                break
            v ^= piv[j]
    gen = list(piv.values())
    X = expand([v & mask for v in gen])
    A = [sum(1 << j for j, g in enumerate(gen) if x & g) for x in bits(mask)]
    phases = {0: 0}
    for g in gen:
        x, z = g & mask, g >> n
        phases.update({x ^ y: (k + bit(x, z) + 2*bit(y, z)) % 4 for y, k in phases.items()})
    assert {v & mask for v in L} == set(X)
    return X, A, phases


def graph(n, pairs):
    rows = [1 << j for j in range(n)]
    for i, j in pairs:
        rows[i] |= 1 << (n+j)
        rows[j] |= 1 << (n+i)
    return expand(rows)


def support(v, n):
    return (v | (v >> n)) & ((1 << n)-1)


def axis(v, n, j):
    return ((v >> j) & 1) | (((v >> (n+j)) & 1) << 1)


def anchors(L, n):
    result = [0]*n
    for S in range(1 << n):
        words = [v for v in L if not support(v, n) & ~S]
        for j in range(n):
            p = {axis(v, n, j) for v in words}
            if len(p) == 2:
                result[j] = max(p)
    return result


def check_graphs(n):
    pairs = list(combinations(range(n), 2))
    total = seen = signs = 0
    for subset in range(1 << len(pairs)):
        edges = [e for k, e in enumerate(pairs) if (subset >> k) & 1]
        reached = {0}
        for _ in range(n):
            for i, j in edges:
                if i in reached or j in reached:
                    reached.update((i, j))
        if len(reached) < n:
            continue
        total += 1
        old = graph(n, edges)
        anchor = anchors(old, n)
        assert not any(anchor) or all(anchor)
        if not all(anchor):
            continue
        seen += 1
        def relabel(v):
            w = 0
            for i, y in enumerate(anchor):
                x = axis(v, n, i)
                h = 0 if not x else 2 if x == y else 1 if x == (1 if y != 1 else 2) else 3
                w |= ((h & 1) << i) | ((h >> 1) << (n+i))
            return w
        L = [relabel(v) for v in old]
        X, A, q = chart(L, n)
        mask = (1 << n)-1
        phases = [q[v & mask] for v in L]
        cols = [sum((1 << j) for j in range(n) if L[1 << j] & (1 << i))
                for i in range(2*n)]
        C = sorted(set(cols+[cols[i] ^ cols[i+n] for i in range(n)])-{0})
        zero_free = trade(C, phases) is None
        can_css = False
        for s in range(1 << (n-1)):
            if not all(x & s in q for x in X):
                continue
            if trade(sorted(set(A)), [(q[x & s]+q[x & ~s]) % 4 for x in X]) is None:
                can_css = True
                break
        assert zero_free == can_css
        signs += can_css
    return total, seen, signs


def hexacode():
    n = 6
    def rotate(t):
        return [0, 2, 3, 1][t]
    def encode(x, y, z):
        a = x ^ y ^ z
        b = x ^ rotate(y) ^ rotate(rotate(z))
        c = x ^ rotate(rotate(y)) ^ rotate(z)
        row = [x, y, z, a, b, c]
        return sum(((v & 1) << j) | ((v >> 1) << (n+j)) for j, v in enumerate(row))
    L = [encode(*r) for r in product(range(4), repeat=3)]
    assert len(set(L)) == 64 and not any(anchors(L, n))
    assert all(bit(x >> n, y) == bit(y >> n, x) for x in L for y in L)
    X, cols, phases = chart(L, n)
    phi = lambda x: phases[X[x]]
    C = [sum(1 << j for j in range(n) if L[1 << j] & (1 << i)) for i in range(2*n)]
    C += [C[i] ^ C[i+n] for i in range(n)]
    assert trade(sorted(set(C)), [phases[x & 63] for x in L]) is None
    cycle = [0, 3, 1, 4]
    wires = [list(range(8)) for _ in range(n)]
    for k in range(4):
        u, v = cycle[k], cycle[(k+1) % 4]
        for j in {min(u, v), 3, 4, 5} - {u, v}:
            wires[j][2*k:2*k+2] = [2*k+1, 2*k]
    for k in range(1, 4):
        wires[cycle[k]][2*k-2:2*k+2] = [2*k, 2*k+1, 2*k-2, 2*k-1]
    for u, v in zip([0, 6, 1, 7], [6, 1, 7, 0]):
        wires[cycle[0]][u] = v
    a, b, t = raw_moment(len(X).bit_length()-1, list(zip(cols, wires)), phi)
    assert b == 0 and a < 0
    # Four edge factors 2^-6, three inner links 4 and a final trace -4.
    assert a*(2**16) == -(len(X)**8)
    return a, b, t


def main():
    assert __debug__, "run with assertions enabled"
    for n in range(2, 6):
        print(n, "qubits; connected graphs, anchored, CSS orbit:", check_graphs(n))
    print("hexacode; raw real, imaginary, nullity:", hexacode())
    print("delayed zeros; (r, nullity):", [(r, delayed(r)) for r in range(2, 21)])


if __name__ == "__main__":
    main()
