"""Small independent exact checks for the priced digit theorems (Python >= 3.9).

No dependencies. Group closure here uses explicit enumeration for clarity.
This is NOT the fast implementation via Hermite or Smith forms.
"""
from itertools import product, permutations
from math import prod, gcd, lcm, comb


def slots(p, mod, g, w):
    """Return the maximizing box sides, generated subgroup and top digit."""
    def mul(d, x):
        return tuple((d*a) % m for m, a in zip(mod, x))
    def add(x, y):
        return tuple((a+b) % m for m, a, b in zip(mod, x, y))
    zero = (0,)*len(mod)
    E = []
    for i, x in enumerate(g):
        d = 1
        while mul(d, x) != zero:
            E.append((w[i]*d, i, d, mul(d, x)))
            d *= p
            assert d <= max(mod)
    H = {zero}
    q = [1]*len(w)
    for _, i, d, x in sorted(E, reverse=True):
        if x in H:
            continue
        H = {add(y, mul(t, x)) for y in H for t in range(p)}
        q[i] *= p
    assert len(H) == prod(q)
    return q, H, max(E, default=None)


def check(p, mod, g, w, b):
    q, H, top = slots(p, mod, g, w)
    zero = (0,)*len(mod)
    n = len(g)
    labels = tuple(range(n))
    def add(x, y):
        return tuple((a+b_) % m for m, a, b_ in zip(mod, x, y))
    def dot(m):
        return sum(v*a for v, a in zip(w, m))
    greedy = [d-1 for d in q]
    L = dot(greedy)
    index = {}
    for m in product(*map(range, q)):
        x = zero
        for k, z in zip(m, g):
            for _ in range(k):
                x = add(x, z)
        index[x] = m
    assert set(index) == H
    chains = set()
    for order in permutations(labels):
        HS = {zero}
        a = [0]*n
        for i in order:
            HH = set(HS)
            x = g[i]
            while x not in HS:
                a[i] += 1
                HH.update(add(x, y) for y in HS)
                x = add(x, g[i])
            HS = HH
        chains.add(tuple(a))
    assert tuple(greedy) in chains and max(map(dot, chains)) == L
    def full_ord(x):
        return lcm(*(m//gcd(m, v) for m, v in zip(mod, x)))
    d = [full_ord(x) for x in g]
    C = [t-t//p if t > 1 else 0 for t in d]
    B = max(v*t for t, v in zip(C, w))
    target = greedy.copy()
    if top is not None:
        price, j, r, _ = top
        assert B == (p-1)*price and r*p == q[j]
        target[j] += b*C[j]
    modulus = p**(b+1)
    best = best0 = 0
    hits = 0
    seen = set()
    def visit(m, counts, sums, free):
        nonlocal best, best0, hits
        if m in seen:
            return
        seen.add(m)
        score = dot(m)
        if free:
            assert counts[zero] == (-1)**sum(m) % modulus
            best0 = max(best0, score)
        if not any(counts.values()):
            return
        hits += 1
        best = max(best, score)
        assert score <= L+b*B
        if B > 0 and score == L+b*B:
            assert len(set(counts.values())) == 1
            assert counts[zero] % p**b == 0 and counts[zero] != 0
        if B > 0 and m == tuple(target):
            assert counts[zero] == (-p)**b % modulus
        # [x] = product_i (1+X_i)^{index[x]_i} gives box-basis coordinates.
        for h in index.values():
            val = sum(c*prod(comb(t, u) for t, u in zip(index[x], h))
                      for x, c in counts.items()) % modulus
            if val:
                v = 0
                while val % p == 0:
                    v += 1
                    val //= p
                assert dot(h)+v*B >= score
        for i, x in enumerate(g):
            t = m[:i]+(m[i]+1,)+m[i+1:]
            if t in seen:
                continue
            cc = {y: (counts[tuple((u-v) % k for u, v, k in zip(y, x, mod))]
                      - counts[y]) % modulus for y in H}
            adds = {add(y, x) for y in sums}
            visit(t, cc, sums | adds, free and zero not in adds)
    visit((0,)*n, {y: int(y == zero) for y in H}, {zero}, True)
    assert tuple(target) in seen and best == L+b*B and best0 == L
    return hits


def mixed():
    g = [(1 << i, 1) for i in range(5)]
    g += [(3, 2), (7, 1), (11, 1), (19, 1), (29, 1)]
    s = {(0, 0)}
    for x, y in g:
        t = {(u ^ x, (v+y) % 3) for u, v in s}
        assert (0, 0) not in t
        s |= t


if __name__ == "__main__":
    mixed()
    cases = total = 0
    for p, mod in [(2, (2, 2)), (2, (4,)), (2, (4, 2)), (2, (8,)),
                   (3, (3,)), (3, (3, 3)), (3, (9,))]:
        elements = list(product(*map(range, mod)))
        for g in product(elements, repeat=2):
            for b in (0, 1, 2):
                for w in [(1, 1), (p, 1), (p+1, 2)]:
                    total += check(p, mod, g, w, b)
                    cases += 1
    for g in [((1,0), (0,1), (2,1)), ((1,0), (1,1), (3,1)), ((1,1), (0,1), (3,0))]:
        for b in (0, 1, 2):
            for w in [(1,1,1), (1,2,4), (2,3,5)]:
                total += check(2, (4,2), g, w, b)
                cases += 1
    print(f"{cases} priced cases; {total} surviving monomials; mixed example OK")
