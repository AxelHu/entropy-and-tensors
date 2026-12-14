#!/usr/bin/env python3
"""Independent integer checks for the catalytic-code identities. No dependencies."""
from itertools import permutations, product
from math import isqrt


def four_squares(m):
    pairs = {}
    for a, b in product(range(isqrt(m) + 1), repeat=2):
        t = a*a + b*b
        if t <= m:
            pairs[t] = (a, b)
            if m-t in pairs:
                return a, b, *pairs[m-t]
    raise AssertionError(m)


def transform(x, rot):
    w, *rest = x
    bs, cs = [], []
    for u, v in zip(rest[:4], rest[4:]):
        bs.append(w-v)
        w += u
        cs.append(w-v)
    a, b, c, d = rot
    quat = ((a, -b, -c, -d), (b, a, -d, c), (c, d, a, -b), (d, -c, b, a))
    return [w, *bs, *(sum(a*b for a, b in zip(row, cs)) for row in quat)]


def gram(m):
    rot = four_squares(m-1)
    cols = [transform([int(i == j) for i in range(9)], rot) for j in range(9)]
    for i, j in product(range(9), repeat=2):
        expected = int((i == j == 0) or (min(i, j) > 0 and abs(i-j) == 4))
        dot = sum(a*b for a, b in zip(cols[i], cols[j]))
        assert (dot-expected) % m == 0


def polar(p):
    """Cycle exponent is Q(v) = sum_{u<v} A[u,v] x_u x_v, over F_2."""
    t = len(p[0])
    rows = [0]*(5*t)
    for j in range(5):
        for i in range(t):
            k = p[(j+1) % 5].index(p[j][i])
            for q in (i, k):
                u, v = j*t+i, ((j+1) % 5)*t+q
                rows[u] ^= 1 << v
                rows[v] ^= 1 << u
    return rows


def quadratic(B, x):
    return sum((row & x & ((1 << u)-1)).bit_count() for u, row in enumerate(B)
               if x >> u & 1) % 2


def zero_moment(B):
    """Binary Gauss sum vanishes iff Q does not vanish on ker(B)."""
    pivots = {}
    for i, row in enumerate(B):
        x = 1 << i
        while row:
            k = row.bit_length()-1
            if k not in pivots:
                pivots[k] = row, x
                break
            h, y = pivots[k]
            row ^= h
            x ^= y
        else:
            if quadratic(B, x):
                return True
    return False


def main():
    for m in range(1, 513):
        gram(m)
    print("nine-register Gram: all moduli 1 through 512")
    p = ((0, 1, 2, 3), (0, 2, 3, 1), (1, 0, 3, 2), (1, 2, 0, 3), (2, 3, 0, 1))
    x = sum(v << (4*i) for i, v in enumerate((2, 6, 7, 3, 2)))
    B = polar(p)
    assert all((row & x).bit_count() % 2 == 0 for row in B)
    assert quadratic(B, x) == 1 and zero_moment(B)
    print("four replicas: translation is radical with quadratic value one")
    for t in range(1, 4):
        ps = list(permutations(range(t)))
        # Simultaneously relabel the bra replicas so that p[0] is identity.
        assert all(not zero_moment(polar((ps[0], *tail)))
                   for tail in product(ps, repeat=4))
        print(t, "replicas:", len(ps)**4, "normalized permutations, no zeros")


if __name__ == "__main__":
    main()
