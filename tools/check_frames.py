#!/usr/bin/env python3
"""Generate binary frames and test their valuation-sensitive rank gaps.

The witness arithmetic is exact. For larger prime powers we eliminate over
Z/p^b without enumerating the words. No external packages are required.
"""
from functools import lru_cache
from itertools import chain
from math import gcd


def hadamard(n):
    """Sylvester orders, and order 12 via the quadratic character of F_11."""
    if n == 1:
        return [[1]]
    if n == 12:
        squares = {i*i % 11 for i in range(1, 11)}
        return [[1]*12] + [
            [1] + [1 if (i-j) % 11 in squares else -1 for j in range(11)]
            for i in range(11)
        ]
    if n % 2 == 0:
        a = hadamard(n//2)
        return [row+row for row in a] + [row+[-x for x in row] for row in a]
    raise ValueError("choose order 2^a or 12*2^a")


def frame(t, order=None):
    """Label columns by their supports. F is first, D is last in the output."""
    assert t >= 2
    next_id, cols = 1, []

    def fresh():
        nonlocal next_id
        next_id += 1
        return next_id-1

    def relation(*indices):
        assert len(set(indices)) == len(indices)
        cols.append(frozenset(indices))

    def negsum(*indices):
        u = fresh()
        relation(*indices, u)
        return u

    def powers(f):
        positive, negative = [0], []
        for _ in range(f):
            negative.append(negsum(*positive))
            positive.append(negsum(negative[-1]))
        return positive, negative

    if order is None:
        # The positive values are 1,1,2,...,2^(f-1).
        f = (t-2).bit_length()
        pos, _ = powers(f)
        support = [pos[0]] + [pos[i+1] for i in range(f) if (t-2) >> i & 1]
    else:
        assert order >= 8 and order % 4 == 0
        b, digits, a = order//4, [], t-1
        while a:
            a, d = divmod(a, b)
            digits.append(d)
        digits.reverse()
        m = len(digits)
        assert m <= order-2
        _, neg = powers((b-1).bit_length())
        h = hadamard(order)
        z = [negsum()] + [fresh() for _ in range(m)]
        u = [negsum(*(z[i] for i in range(m) if row[i+1] > 0)) for row in h]
        aux = negsum(*(u[r] for r in range(order) if h[r][m+1] > 0))
        for i, digit in enumerate(digits):
            relation(z[i+1], aux, *(u[r] for r in range(order) if h[r][i+1] > 0),
                     *(neg[j] for j in range(len(neg)) if digit >> j & 1))
        support = [z[-1]]

    # Slack variable forces the all-but-last column D to vanish under the dual.
    fresh()
    d = frozenset(range(next_id))
    negsum(*support)
    cols.append(d)
    return [frozenset(range(1, next_id))] + cols


def det(a):
    """Fraction-free integer determinant."""
    a = [row[:] for row in a]
    prev, sign, n = 1, 1, len(a)
    for i in range(n-1):
        if not a[i][i]:
            j = next((j for j in range(i+1, n) if a[j][i]), None)
            if j is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign = -sign
        pivot = a[i][i]
        for j in range(i+1, n):
            for k in range(i+1, n):
                x = pivot * a[j][k] - a[j][i] * a[i][k]
                assert x % prev == 0
                a[j][k] = x // prev
        prev = pivot
    return sign * a[-1][-1]


def check_frame(t, cols):
    m = len(cols)
    assert cols[0] == set(range(1, m))
    assert cols[-1] == set(range(m-1))

    def rows(cols):
        return [[int(i in col) for i in range(m)] for col in cols]
    d = det(rows([{0}] + cols[1:]))
    assert abs(d) == 1
    assert det(rows(cols)) == -t * d


def rank(rows, p, b):
    """Log_p of the size of the span of the given rows over Z/p^b."""
    modulus, ans = p**b, 0
    a = [[x % modulus for x in row] for row in rows]
    while a and a[0]:
        pivot, r, c = min((gcd(x, modulus), i, j)
                          for i, row in enumerate(a) for j, x in enumerate(row))
        if pivot == modulus:
            break
        lead = a.pop(r)
        u = pow(lead[c]//pivot, -1, modulus)
        lead = [(u*x) % modulus for x in lead]
        a = [[(x-(row[c]//pivot)*y) % modulus for j, (x, y) in enumerate(zip(row, lead))
              if j != c] for row in a]
        size = modulus//pivot
        while size > 1:
            ans += 1
            size //= p
    return ans


def test_witness(t, cols, p, b):
    m = len(cols)
    all_i = set(range(m))
    vec = lambda s: tuple(int(i in s) for i in range(m))
    x = [frozenset([vec([i])]) for i in range(m)]
    bcols = [frozenset([vec(s)]) for s in cols]
    join = lambda ss: frozenset(chain.from_iterable(ss))
    X = lambda s: join(x[i] for i in s)
    U, A, B, C = X(all_i), x[0], x[1], x[-1]
    F, D, T, P = bcols[0], bcols[-1], join(bcols[1:]), join(bcols)
    G = frozenset([vec(all_i)])
    H = frozenset([(1-t,)+(1,)*(m-2)+(0,), (0,)*(m-1)+(t,)])
    W, V, R = U-A, U-B, A|D

    @lru_cache(None)
    def r(s):
        return rank(s, p, b)

    l = lambda x, y: r(x|y)-r(y)
    i = lambda x, y: r(x)+r(y)-r(x|y)
    j = lambda x, d, y: r(d|y)-r(d)-r(x|d|y)+r(x|d)
    mu = lambda v: i(H, v)
    K = sum(i(y, U-y) for y in x)
    K += sum(l(G, y|X(all_i-s))+l(y, X(s)) for s, y in zip(cols, bcols))
    E = r(F)-r(G)+i(G, A)+l(G, F|A)+j(R, D, T)+i(G, T)
    O = r(B)-r(G)+i(G, V)+l(G, U)+i(G, W)+i(A, T)+i(C, G)+j(R, D, C|G)+l(H, U)
    L = mu(R)+mu(C)+mu(G)+2*mu(P)-mu(D)-mu(V)-2*r(H)-l(F, T)
    assert (K, E, O) == (0, 0, 0)
    return K+E+O-L


def main():
    nframes, nwitness = 0, 0
    for order, limit in [(None, 200), (8, 64), (12, 100), (16, 100)]:
        for t in range(2, limit+1):
            check_frame(t, frame(t, order))
            nframes += 1
    for p, a in [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (5, 1), (7, 1)]:
        t = p**a
        for order in (None, 8, 12):
            cols = frame(t, order)
            for b in range(1, 2*a+3):
                value = test_witness(t, cols, p, b)
                assert value == -min(a, max(0, b-a))
                nwitness += 1
    print(f'Checked {nframes} binary frames and {nwitness} prime-power witnesses.')


if __name__ == '__main__':
    main()
