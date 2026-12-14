#!/usr/bin/env python3
"""Independent finite checks for the character-profile example.

Build the two pairing matrices over Z/(p^2) for each central character.
Compute image size via unit pivots followed by ordinary prime-field pivots.
No external dependencies.  This does not search over TPP subsets.
"""
from collections import Counter
from itertools import product


def block_polynomial(p, n):
    for a in product(range(p), repeat=n):
        if all((pow(x, n, p) + sum(c * x**i for i, c in enumerate(a))) % p
               for x in range(p)):
            return a
    raise AssertionError("missing root-free polynomial")


def companion(p, n):
    a = block_polynomial(p, n)
    return [[(-a[i] if j+1 == n else int(i == j+1)) % p
             for j in range(n)] for i in range(n)]


def join(*blocks):
    n = sum(map(len, blocks))
    result = []
    for b in blocks:
        offset = len(result)
        result.extend([0]*offset + r + [0]*(n-offset-len(b)) for r in b)
    return result


def scalar(u, n):
    return [[u * int(i == j) for j in range(n)] for i in range(n)]


def blocks(p, r, s, u, v):
    m = r+s
    T = join(*([companion(p, 3)]*(r % 2) +
               [companion(p, 2)]*((r - 3*(r % 2))//2)))
    pencil = [[p * (u * int(i == j) + v * T[i][j]) for j in range(r)]
              for i in range(r)]
    return (join(scalar(u, m), scalar(p*v, s)),
            join(scalar(u, s), scalar(p*u, r), scalar(p*v, s), pencil))


def image_log(A, p, precision=2):
    # Elementary row and column operations over Z/(p^precision).
    mod = p**precision
    for i, row in enumerate(A):
        for j, t in enumerate(row):
            if t % p:
                f = pow(t, -1, mod)
                rest = [[(a - r[j]*f*row[b]) % mod for b, a in enumerate(r) if b != j]
                        for h, r in enumerate(A) if h != i]
                return precision + image_log(rest, p, precision)
    if precision == 1:
        return 0
    return image_log([[t//p for t in r] for r in A], p, precision-1)


def check(p, r, s):
    m = r+s
    hist = [Counter(), Counter()]
    weights = [dict(), dict()]
    q = p*p
    for u, v in product(range(q), range(p)):
        for i, A in enumerate(blocks(p, r, s, u, v)):
            d = image_log(A, p)
            conductor = 3 if u % p else (2 if u or v else 0)
            hist[i][conductor, d] += p**(4*m+2*s-2*d)
            weights[i][u, v] = d
    assert hist[0] == hist[1]
    assert sum(p**(2*d)*c for (_, d), c in hist[0].items()) == p**(4*m+2*s+3)
    if s != 1:
        return hist[0]
    profiles = []
    for i, w in enumerate(weights):
        high = {(a, b) for a, b in w
                if all((u*a+p*v*b) % q == 0 for (u, v), d in w.items() if d < m)}
        expected = {(a, b) for a, b in w if (b == 0 if i == 0 else a % p == 0)}
        assert high == expected
        profiles.append(high)
    return hist[0], profiles


def max_length(p, labels):
    """Dynamic programming over attainable sum sets, not a digit formula."""
    current = {frozenset({(0, 0)})}
    length = 0
    while current:
        nxt = set()
        for S in current:
            for a, b in labels:
                T = {((a+x) % (p*p), (b+y) % p) for x, y in S}
                if (0, 0) not in T:
                    nxt.add(S | T)
        if not nxt:
            return length
        length += 1
        current = nxt
    raise AssertionError


if __name__ == "__main__":
    for prime in (2, 3, 5, 7):
        for width in range(2, 8):
            h, (A, B) = check(prime, width, 1)
            k = check(prime, width, width)
            assert set(h) >= {(2, 1), (3, 2*width+2)}
            counts = Counter()
            for (r, d), a in h.items():
                for (t, e), b in k.items():
                    counts[max(r, t), d+e] += a*b*prime**4
            assert sum(prime**(2*d)*a for (_, d), a in counts.items()) == prime**(14*width+16)
            assert counts[0, 0] == prime**(14*width+10)
            assert all(a % ((prime-1)*prime**(r-1)) == 0
                       for (r, _), a in counts.items() if r)
            assert len(A) == len(B) == prime**2
        if prime <= 3:
            assert max_length(prime, A) == prime**2 - 1
            assert max_length(prime, B) == 2*(prime-1)
        print(f"p={prime}: six crossed products: degree bands, orbit counts and high-price subgroups OK")
