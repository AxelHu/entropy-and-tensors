#!/usr/bin/env python3
"""Check the finite tests in Forcing entropy profiles by perfect secret sharing.

No optimization solver or third-party dependencies. This checks the finite
tables, not the universal inequalities or the polymatroid implications.
"""

from itertools import product
from check_rank_gap import bits, coefficients, gap, MASKS


def forms(a, b, c):
    y = (a, b, c, a + b, a + c, b + c, a + b + c, a - b)
    return tuple(t % 4 for t in y + tuple(2 * t for t in y[:7]))


def projections():
    words = [forms(*z) for z in product(range(4), repeat=3)]
    # Bit masks for a zero observation and for a zero twist at d=1.
    ordinary, twisted = [[sum(1 << s for s, row in enumerate(words) if row[i] == x)
                          for i in range(15)] for x in (0, 2)]
    full = (1 << 64) - 1
    parent = list(range(8, 15)) + [11] + [None] * 7
    for i, j in enumerate(parent):
        z = full if j is None else ordinary[j]
        assert not (ordinary[i] & twisted[i])
        assert not ((ordinary[i] | twisted[i]) & ~z)
        assert ordinary[i].bit_count() == twisted[i].bit_count() == z.bit_count() // 2

    # Intersection of the kernels of all observations in a subset.
    fixed = [full]
    for g in ordinary:
        fixed += [s & g for s in fixed]
    for s in fixed:
        rank = bits(s.bit_count())
        for i, j in enumerate(parent):
            z = full if j is None else ordinary[j]
            gain = bits((s & z).bit_count()) - bits((s & ordinary[i]).bit_count())
            # A private coalition admits a kernel word at secret 1.
            assert gain == int(bool(s & z & twisted[i]))
        assert rank <= 6
    # H combines a-b (bit 7 of the mask) with 2c (bit 10).
    obs = [m | ((1 << 10) if m & 128 else 0) for m in MASKS]
    profile = [6 - bits(fixed[s].bit_count()) for s in obs]
    c = coefficients()
    assert gap(c, profile) == -1
    assert (sum(max(v, 0) * s.bit_count() for v, s in zip(c, obs)),
            sum(max(-v, 0) * s.bit_count() for v, s in zip(c, obs))) == (78, 63)
    print(f'All {len(fixed) * 15} access digits agree; packet weights 78 and 63.')


def amplifier():
    # The two owners are a complementary low pair. Their original bits
    # range over (x, x+d). All other owner pads are unused in this sequence.
    # Encode each bit-valued linear form as its row over the binary field.
    d, x, b, c, u0, u1, u2, v0, v1, v2 = (1 << i for i in range(10))
    u, v = (u0, u1, u2), (v0, v1, v2)
    owners = [(x, b), (x ^ d, c)]
    sel = [(d ^ u[i], v[i]) for i in range(3)]
    tests = [(u[i] ^ v[(i + 1) % 3], sel[i] + sel[(i + 1) % 3]) for i in range(3)]
    tests.extend([(u0 ^ b, owners[0] + sel[0]), (u0 ^ c, owners[1] + sel[0])])
    tests.extend((u[i], sel[i]) for i in range(3))

    def private(rows):
        return any(all(not ((a & z).bit_count() & 1) for a in rows)
                   for z in range(1, 1 << 10, 2))

    past = ()
    for current, witness in tests:
        assert private(witness + past)
        past += (current,)
        assert not private(witness + past)
    assert private(past)
    assert all(private(o + past) for o in owners)
    assert not private(owners[0] + owners[1])
    print('Three-cycle: all eight fresh-helper transitions verified.')


if __name__ == '__main__':
    projections()
    amplifier()
