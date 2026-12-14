"""Small independent checks for the slice-descent preprint (Python >= 3.10).

No numerical optimization: compare an explicit cover with a rational packing,
including the determinant-polynomial coefficients and marginal checks.  Also
check the translated intervals for cyclic sharpness and a twisted F4/F2
scalar-extension identity directly on basis vectors.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb, factorial, prod


def compositions(n, k):
    if k == 1:
        yield (n,)
        return
    for a in range(n + 1):
        for rest in compositions(n - a, k - 1):
            yield (a,) + rest


def singlet(d, k, m):
    """Expand a product of minors into ordinary monomials."""
    low, b = divmod(k * m, d)
    row = [low + (i < b) for i in range(d)]
    left = row[:]
    coeff = {(0,) * (k * d): 1}
    for _ in range(m):
        rows = sorted(range(d), key=lambda i: -left[i])[:k]
        for i in rows:
            left[i] -= 1
        nxt = defaultdict(int)
        for sigma in permutations(range(k)):
            sign = (-1) ** sum(s > t for j, s in enumerate(sigma) for t in sigma[j+1:])
            for x, c in coeff.items():
                y = list(x)
                for i, a in zip(rows, sigma):
                    y[i*k + a] += 1
                nxt[tuple(y)] += sign * c
        coeff = {x: c for x, c in nxt.items() if c}
    assert not any(left) and coeff
    marg = [Counter() for _ in range(d)]
    for x, c in coeff.items():
        assert all(sum(x[a::k]) == m for a in range(k))
        mass = c * c * prod(map(factorial, x))
        for i in range(d):
            u = x[i*k:(i+1)*k]
            assert sum(u) == row[i]
            marg[i][u] += mass
    for i in range(d):
        assert set(marg[i]) == set(compositions(row[i], k))
        assert len(set(marg[i].values())) == 1
    return marg


def uniform(d, r, m):
    marg = singlet(d, r+1, m)
    total = sum(marg[0].values())
    avg = Counter()
    for row in marg:
        for u, mass in row.items():
            avg[u[:-1]] += Q(mass, d*total)
    assert sum(avg.values()) == 1
    packing = 1 / max(avg.values())
    L = (r+1)*m // d + 1
    points = list(product(range(m+1), repeat=r))
    den = d*L - r*m
    cost = {a: Q(max(0, L-sum(a)), den) for a in points}
    # Dynamic programming over slots tests EVERY lower-box constraint.
    dp = {(0,)*r: Q(0)}
    for _ in range(d):
        nxt = {}
        for old, x in dp.items():
            for a, w in cost.items():
                y = tuple(i+j for i, j in zip(old, a))
                if max(y) <= m:
                    nxt[y] = min(nxt.get(y, d+1), x+w)
        dp = nxt
    assert set(dp) == set(points) and min(dp.values()) >= 1
    assert d*sum(cost.values()) == packing == Q(d*comb(L+r, r+1), den)
    return sum(map(len, marg))


def shifts(j, L):
    b = []
    t = 0
    for u in j:
        b.append(-t)
        t += max(0, L-u)
    return b


def cyclic(d, n):
    L = 2*(n-1)//d + 1
    size = d*L-n+1
    count = 0
    for j in compositions(size-1, d):
        b = shifts(j, L)
        for t in range(n):
            assert any((t+h)%n < L-u for h, u in zip(b, j))
            count += 1
    return count


def f4(a, b):
    # x^2 = x+1, bits encode the constant and x coefficients.
    z = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
    return z ^ 7 if z & 4 else z


def conjugate(a, k):
    return f4(a, a) if k % 2 else a


def twisted_f4():
    count = 0
    for j in compositions(3*1-2, 3):
        b = shifts(j, 1)
        for basis in product((1, 2), repeat=3):
            terms = []
            for t in range(2):
                x, y, z = [conjugate(a, t+h) for a, h in zip(basis, b)]
                terms.append(f4(f4(x, y), z))
            assert terms[0] ^ terms[1] == (terms[0] >> 1)
            for k in range(3):
                M = []
                for u, v in product((1, 2), repeat=2):
                    vec = [u, v, basis[k]]
                    vec[k], vec[2] = vec[2], vec[k]
                    x, y, z = [conjugate(a, h) for a, h in zip(vec, b)]
                    M.append(f4(f4(x, y), z) >> 1)
                assert (M[0]*M[3]) ^ (M[1]*M[2])
            count += 1
    return count


if __name__ == "__main__":
    cases = [(d, r, m) for d in range(2, 5) for r in range(1, d)
             for m in range(4 if r < 3 else 3)]
    print("boxes:", len(cases), "composition entries:", sum(uniform(*c) for c in cases))
    print("translated blocks:", sum(cyclic(d, n) for d in range(2, 6) for n in range(1, 14)))
    print("twisted basis triples:", twisted_f4())
