#!/usr/bin/env python3
"""Exact scheduling exponents for spectral flags, with small independent checks.

Standard library only. Example: python3 tools/check_flags.py 2 3 2 1
means p=2, C of type (3,2,1), i.e. C8 x C4 x C2. Use small types:
the scheduler enumerates integer partitions, not subgroups.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import isqrt
import sys


def conjugate(A):
    return tuple(sum(x >= j for x in A) for j in range(1, A[0]+1))


def layouts(t, A):
    # Weak submajorization: t can be strictly less than sum(A).
    def visit(parts, left, cap):
        if not left:
            yield parts
            return
        room = sum(A[:len(parts)+1]) - sum(parts)
        for k in range(1, min(room, cap, left)+1):
            yield from visit(parts+(k,), left-k, k)
    yield from visit((), t, t)


def drop(xs):
    for i, x in enumerate(xs):
        if not i or xs[i-1] != x:
            yield x, xs[:i] + xs[i+1:]


def solve(p, A):
    n, a = sum(A), A[0]
    clip = (n-1)*(a-1)
    impossible = -p**(2*n+clip+3)

    @lru_cache(None)
    def best(j, cols, rows):
        # Rows can cash in at j only using capacity previously emitted by
        # columns. The next column is emitted at j+1.
        if not rows:
            return 0 if not cols else impossible
        if len(cols) > clip-j:
            return impossible
        ans = impossible
        if j >= 0:
            budget = sum(rows)-sum(cols)
            for h, rest in drop(rows):
                if h <= budget:
                    ans = max(ans, (p**h-1)*p**(clip-j) + best(j, cols, rest))
        if j < clip:
            ans = max(ans, best(j+1, cols, rows))
            for d, rest in drop(cols):
                ans = max(ans, -(p-1)*d*p**(clip-j-1) + best(j+1, rest, rows))
        return ans

    B = conjugate(A)
    ans = max(best(-a, D, H) for t in range(n+1)
              for D in layouts(t, B) for H in layouts(t, A))
    best.cache_clear()
    return Fraction(ans, p**clip)


def square(p, A):
    m, d = len(A)//2, A.count(2)
    if not m:
        return Fraction(0)
    return (p-1)**2 * sum((Fraction(min(d, (i+1)*m) - min(d, i*m), p**i)
                          for i in range(d)), Fraction(0))


class Small:
    def __init__(self, p, A):
        self.p, self.n, self.a = p, sum(A), max(A)
        self.orders = [p**a for a in A]
        self.C = list(product(*(range(n) for n in self.orders)))
        self.zero = self.C[0]
        self.kill = {u: {v for v in self.C if not self.level(u, v)} for u in self.C}

    def add(self, x, y):
        return tuple((a+b) % n for a, b, n in zip(x, y, self.orders))

    def times(self, x):
        return tuple(self.p*a % n for a, n in zip(x, self.orders))

    def level(self, u, v):
        q = self.p**self.a
        z = sum(a*b*(q//n) for a, b, n in zip(u, v, self.orders)) % q
        k = 0
        while z:
            z = z*self.p % q
            k += 1
        return k

    def flags(self, V=()):
        if not V:
            V = (frozenset({self.zero}),)
        H = V[-1]
        if len(H) == len(self.C):
            yield V
            return
        tails = set()
        for x in self.C:
            if x not in H and self.times(x) in H:
                L = set(H)
                for _ in range(self.p-1):
                    L |= {self.add(v, x) for v in list(L)}
                tails.add(frozenset(L))
        for K in tails:
            yield from self.flags(V+(K,))

    def spectrum(self, V):
        p, n = self.p, self.n
        L = (p+1)*len(self.C)
        counts = Counter()
        for i in range(1, n+1):
            for x in V[i]:
                y = self.times(x)
                w = L**(n-i)
                counts[x] += p*w
                counts[y] -= (p+1)*w
                counts[self.times(y)] += w
        del counts[self.zero]
        assert len(counts) == len(self.C)-1 and min(counts.values()) > 0
        hist = Counter()
        for u, ker in self.kill.items():
            ell = sum(m*self.level(u, v) for v, m in counts.items())
            cut = max(i for i, H in enumerate(V) if H <= ker)
            assert ell == sum((p-1)*p**i*L**(n-i) for i in range(cut+1, n+1))
            hist[ell, cut] += 1
        return hist

    @lru_cache(None)
    def spans(self, H, x):
        K = set(H)
        while True:
            L = K | {self.add(y, x) for y in K}
            if len(L) == len(K):
                return frozenset(K)
            K = L

    def score(self, V, w):
        # Direct cyclic-digit algorithm on the actual group.
        slots = []
        for i, weight in enumerate(w):
            for x in V[i+1]-V[i]:
                y = x
                for t in range(self.a):
                    if y != self.zero:
                        slots.append((weight*self.p**t, y))
                    y = self.times(y)
        H = V[0]
        val = 0
        for price, x in sorted(slots, reverse=True):
            if price and x not in H:
                H = self.spans(H, x)
                val += price*(self.p-1)
        return val

    def check(self, expected):
        flags = list(self.flags())
        assert len({tuple(sorted(self.spectrum(V).items())) for V in flags}) == 1
        K = (self.a-1)*(self.n-1)
        grid = [self.p**(K-j) for j in range(K+1)] + [0]
        diff = 0
        for tail in combinations_with_replacement(grid, self.n-1):
            w = (grid[0],)+tail
            s = [self.score(V, w) for V in flags]
            diff = max(diff, max(s)-min(s))
        assert Fraction(diff, self.p**K) == expected
        self.spans.cache_clear()
        return len(flags)


if __name__ == "__main__":
    if len(sys.argv) > 1:
        prime, *typ = map(int, sys.argv[1:])
        assert prime >= 2 and all(prime % k for k in range(2, isqrt(prime)+1))
        assert typ and min(typ) > 0
        print(solve(prime, tuple(sorted(typ, reverse=True))))
    else:
        for prime in (2, 3, 5):
            checked = 0
            for r in range(1, 5):
                for d in range(r+1):
                    A = (2,)*d + (1,)*(r-d)
                    assert solve(prime, A) == square(prime, A)
                    checked += 1
            print(f"p={prime}: {checked} exponent-at-most-p^2 schedules match the formula")
        for prime, A in ((2, (2, 1)), (2, (2, 2)), (2, (3, 1)), (3, (2, 1))):
            value = solve(prime, A)
            count = Small(prime, A).check(value)
            print(f"p={prime}, type {A}: {count} flags, spectra agree, gap = {value}")
        assert solve(2, (2, 2, 2)) == Fraction(7, 4)
