#!/usr/bin/env python3
"""Check the eight-observer arithmetic independently of the Lean development.

Uses only Python's standard library. This script does not prove the universal
inequality: the argument is in the paper and checked in RankGap/*.lean.
"""

from fractions import Fraction
from itertools import product

NAMES = 'ABCDEFGH'
MASKS = range(1 << len(NAMES))
ROWS = (
    ((1, 0, 0),), ((0, 1, 0),), ((0, 0, 1),), ((1, 1, 0),),
    ((1, 0, 1),), ((0, 1, 1),), ((1, 1, 1),), ((1, -1, 0), (0, 0, 2)),
)
# Left and right hand sides of the 38-term inequality.
POS = 'A A A B B C F G G AC AC BC CH DE DE GH ABD ABD ABD ABH ACE ' \
      'AFG AFG BCF BEG CDG CDG ABCG ABCH DEFH DEFH'
NEG = 'D H AB AF AF AG BE CD CG DH ABC ABC ABC ABC ABC ACG ACH ADE BCG ' \
      'DEF DEG ABDE ABCDG'


def index(letters):
    return sum(1 << NAMES.index(ch) for ch in set(letters))


def coefficients():
    out = [0] * 256
    for sign, terms in ((1, POS), (-1, NEG)):
        for token in terms.split():
            out[index(token)] += sign
    return out


def bits(number):
    assert number > 0 and (number & (number - 1)) == 0
    return number.bit_length() - 1


def field_rank(rows, binary):
    a = [[Fraction(x) if not binary else x % 2 for x in row] for row in rows]
    r = 0
    for j in range(3):
        k = next((s for s in range(r, len(a)) if a[s][j]), None)
        if k is None:
            continue
        a[k], a[r] = a[r], a[k]
        if not binary:
            a[r] = [v / a[r][j] for v in a[r]]
        for s in range(r + 1, len(a)):
            v = a[s][j]
            row = [x - v * y for x, y in zip(a[s], a[r])]
            a[s] = [x % 2 for x in row] if binary else row
        r += 1
    return r


def gap(c, h):
    return sum(n * x for n, x in zip(c, h))


def main():
    c = coefficients()
    assert sum(x != 0 for x in c) == 38
    w = [sum(c[m] for m in MASKS if (m >> i) & 1) for i in range(8)]
    assert w == [0, 1, 0, 1, 1, 3, 3, 3]
    h, r2, rq = [], [], []
    for mask in MASKS:
        rows = [row for i, block in enumerate(ROWS) if (mask >> i) & 1 for row in block]
        image = {tuple(sum(x * y for x, y in zip(row, z)) % 4 for row in rows)
                 for z in product(range(4), repeat=3)}
        h.append(bits(len(image)))
        r2.append(field_rank(rows, binary=True))
        rq.append(field_rank(rows, binary=False))
    assert h[255] == 6
    assert all(h[255 ^ (1 << i)] == h[255] for i in range(8))
    assert gap(c, r2) == gap(c, rq) == 0
    assert {m: r2[m] + rq[m] - h[m] for m in MASKS if r2[m] + rq[m] != h[m]} == {
        index('GH'): 1
    }
    assert gap(c, h) == -1
    print('All 256 projections checked; all single deletions retain 6 bits.')
    print('Coordinate weights:', w)
    print('Only exceptional subset: GH. Ranks mod 2, over Q, in bits over Z/4:',
          r2[index('GH')], rq[index('GH')], h[index('GH')])
    print('Functional values mod 2, over Q, over Z/4:', gap(c, r2), gap(c, rq), gap(c, h))


if __name__ == '__main__':
    main()
