"""Finite checks for Wire moments on graph tensors.
Use Python 3.10+, no dependencies; run with assertions enabled.
A permutation array gives the ket supplying each bra slot.
"""
from check_four import zero_levels
from random import Random
from collections import defaultdict


def from_cycles(t, cycles):
    p = list(range(t))
    used = set()
    for c in cycles:
        assert len(c) == len(set(c)) and not used.intersection(c)
        used.update(c)
        for i, j in zip(c, c[1:] + c[:1]):
            p[i] = j
    return p


def inverse(p):
    a = [None]*len(p)
    for i, x in enumerate(p):
        a[x] = i
    return a


def compose(p, q):
    return [p[x] for x in q]


def detector(j):
    assert j >= 1
    t = 3*j+2
    a = [3 + 3*i for i in range(j)]
    b = [n + 1 for n in a[:-1]]
    c = [n + 2 for n in a[:-1]]
    T = from_cycles(t, [[0, 1, 2]])
    R = from_cycles(t, [[0, 1, 2], [a[-1]]+b+[t-1]] +
                    [[x, z] for x, z in zip(a, c)])
    S0, W0 = [], []
    for i in range(j-1):
        plus, eq = (S0, W0) if (j-i)%2 == 0 else (W0, S0)
        plus.append([a[i], b[i], a[i+1]])
        eq.append([b[i], c[i]])
    def rest(extra, cycles):
        return sorted(set(range(3, t)) - {extra} - {k for v in cycles for k in v})
    s = a[0] if j%2 else c[0]
    S = from_cycles(t, [[0, s, 1] + rest(s, S0) + [2]] + S0)
    W = from_cycles(t, [[0, 2, a[-1], 1] + rest(a[-1], W0)] + W0)
    return [list(range(t)), inverse(T), inverse(compose(T, S)), R, inverse(W)]



def partition(items, conflict):
    """Greedily place nonconflicting items on common copies."""
    layers = []
    for x in items:
        for layer in layers:
            if all(not conflict(x, y) for y in layer):
                layer.append(x)
                break
        else:
            layers.append([x])
    return layers


def graph(edges):
    nb = defaultdict(set)
    for i, j in edges:
        nb[i].add(j)
        nb[j].add(i)
    assert set(nb) == set(range(len(nb)))
    return nb


def compile_wires(edges, terms):
    """terms = (site i, site j, variable at i, variable at j, sign).
    Reserve None for each site's anchor. Return permutations and exponent
    k such that the normalized contraction equals d^k times the unnormalized
    sum over the displacement labels occurring in terms.
    """
    nb = graph(edges)
    star = {i: nb[i] | {i} for i in nb}
    ball = {i: set.union(*(star[j] for j in star[i])) for i in nb}
    center = {i: min(nb[i]) for i in nb}
    wires = [[] for _ in nb]
    def fresh():
        t = len(wires[0])
        for w in wires:
            w.extend([t, t+1])
        return t, t+1

    uses = defaultdict(list)
    extra = []
    power = 0
    for layer in partition(terms, lambda x,y: star[x[0]] & star[y[0]]):
        k, l = fresh()
        for i, j, x, y, eps in layer:
            assert x is not None and y is not None and j in nb[i] and abs(eps) == 1
            s, r = (k, l) if eps == 1 else (l, k)
            for var, slot in [((i,x),(s,r)), ((i,None),(r,s)),
                              ((j,y),(k,k)), ((j,None),(l,l))]:
                uses[var].append(slot)
                ket, bra = slot
                wires[var[0]][bra] = ket
            power -= 4
            for z in nb[i] - {j}:
                extra.append((z, [(k,k), (l,l)]))
                power -= 1

    power += sum(x is None for i, x in uses)
    chains = [(i, v) for (i, _), v in uses.items()] + extra
    links = []
    for i, occurrences in chains:
        anchor, *rest = occurrences
        for leaf in rest:
            links.append((i, list(anchor), leaf))
            # Reconnect in order after slot assignment.
            anchor = anchor[0], None

    # Different chains at a common site cannot share a layer, but greedy
    # layering may change the order. Assign slots first, then hook links.
    for layer in partition(links, lambda x,y: ball[center[x[0]]] & ball[center[y[0]]]):
        k, l = fresh()
        for i, root, _ in layer:
            root.extend((k, l))
            c = center[i]
            for z in star[c] - {i}:
                wires[z][k], wires[z][l] = l, k
            power -= 1 + len(nb[c])
    for i, (ka, ba, k, l), (kb, bb) in links:
        if ba is None:
            ba = prev
        assert wires[i][ba] == ka and wires[i][bb] == kb
        wires[i][ba], wires[i][k] = k, ka
        wires[i][bb], wires[i][l] = l, kb
        prev = k
    for w in wires:
        assert sorted(w) == list(range(len(w)))
    return wires, power


def variables(edges, terms, wires, h):
    """Two polynomials as lists of scalar coefficient terms."""
    names = {}
    def name(i, x):
        return h * names.setdefault((i, x), len(names))
    direct, actual = [], []
    def edge(poly, i, j, u, v, eps):
        if i > j:
            i, j, u, v = j, i, v, u
        for a, row in enumerate(edges[i, j]):
            for b, coef in enumerate(row):
                if coef:
                    poly.append((u+a, v+b, eps*coef))
    for i,j,x,y,eps in terms:
        edge(direct, i,j,name(i,x),name(j,y),eps)
    t = len(wires[0])
    for i,j in edges:
        for s in range(t):
            edge(actual,i,j,h*(t*i+s),h*(t*j+s),1)
            edge(actual,i,j,h*(t*i+wires[i][s]),h*(t*j+wires[j][s]),-1)
    return (direct,h*len(names)), (actual,h*len(wires)*t)


def gauss_binary(poly, n):
    """Return (sign or zero, log2 magnitude)."""
    rows = [0]*n
    for i,j,c in poly:
        assert i != j
        if c % 2:
            rows[i] ^= 1 << j
            rows[j] ^= 1 << i
    sign = 1
    linear = steps = 0
    for i in range(n):
        if not rows[i]:
            continue
        j = (rows[i] & -rows[i]).bit_length() - 1
        a = rows[i] ^ (1 << j)
        b = rows[j] ^ (1 << i)
        rows[i] = rows[j] = 0
        s, r = linear>>i & 1, linear>>j & 1
        linear &= ~((1 << i) | (1 << j))
        linear ^= (a & b) ^ (s*b) ^ (r*a)
        if s*r:
            sign = -sign
        for mask, shift in [(a,b | (1 << i)), (b,a | (1 << j))]:
            while mask:
                bit = mask & -mask
                rows[bit.bit_length()-1] ^= shift
                mask -= bit
        steps += 1
    return (0,0) if linear else (sign, n-steps)


def gauss_three(poly, n):
    """Sparse square completion mod 3. Return (power of i mod 4,
    twice the base-3 logarithm of the amplitude)."""
    a = [dict() for _ in range(n)]
    def add(i,j,c):
        z = (a[i].get(j, 0) + c) % 3
        if z:
            a[i][j] = z
        else:
            a[i].pop(j, None)
    for i,j,c in poly:
        add(i,j,-c)
        add(j,i,-c)
    phase = rank = 0
    for i in range(n):
        if not a[i]:
            continue
        if i not in a[i]:
            j = next(iter(a[i]))
            # Choose one of e_i ± e_j to get a nonzero diagonal.
            s = 1 if (a[j].get(j,0)-a[i][j]) % 3 else -1
            diagonal = a[j].get(j,0) - s*a[i][j]
            for k,u in list(a[j].items()):
                if k != i:
                    add(k,i,s*u)
                    add(i,k,s*u)
            add(i,i,diagonal)
        t = a[i].pop(i)
        rank += 1
        phase = (phase + (1 if t == 1 else -1)) % 4
        for j,u in a[i].items():
            a[j].pop(i)
            for k,v in a[i].items():
                add(j,k,-t*u*v)
        a[i].clear()
    return phase, 2*n-rank


def check_case(edges, terms, h, p):
    wires, power = compile_wires(edges, terms)
    direct, actual = variables(edges, terms, wires, h)
    gauss = gauss_binary if p == 2 else gauss_three
    s1,m1 = gauss(*direct)
    s2,m2 = gauss(*actual)
    assert s1 == s2
    if p == 3 or s1:
        scale = 1 if p == 2 else 2
        assert m1 + scale*h*power == m2 - scale*actual[1]
    return len(wires[0])


def cycle(n):
    return [(i,i+1) for i in range(n-1)] + [(0,n-1)]


def check_compiler():
    rng = Random(12309)
    cases = 0
    for p in (2,3):
        for n in (5,7,12):
            for h in (1,2):
                for k in range(5):
                    def mat():
                        a = [[int(i == j) for j in range(h)] for i in range(h)]
                        for _ in range(6):
                            i = rng.randrange(h)
                            a[i] = [(p-1)*x % p for x in a[i]]
                            if h > 1:
                                a[i] = [(x+y)%p for x,y in zip(a[i],a[1-i])]
                        return a
                    edges = {ij: mat() for ij in cycle(n)}
                    terms = []
                    for _ in range(6+k):
                        i,j = rng.choice(list(edges))
                        if rng.randrange(2):
                            i,j = j,i
                        terms.append((i,j,rng.randrange(2),rng.randrange(2),rng.choice([-1,1])))
                    check_case(edges, terms, h, p)
                    cases += 1
            if n%2:
                # One square, with equality via the complementary even path.
                terms = [(0, 1, 0, 0, 1)]
                for mid in range(2,n,2):
                    terms += [(mid,mid-1,0,0,1), (mid,(mid+1)%n,0,0,-1)]
                check_case({ij:[[1]] for ij in cycle(n)}, terms, 1, p)
                cases += 1
    print(cases, 'wire compilations agree by independent exact phase elimination')


if __name__ == "__main__":
    for j in range(1,17):
        p = detector(j)
        assert zero_levels(p) == {j}
    print('single-level pentagon tests: 1 to 16')
    check_compiler()
