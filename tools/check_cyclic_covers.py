"""Exact small checks for the determinant law and the one-orbit cyclic lift."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod


def determinant_law(lengths):
    # Multiply determinants in the dehomogenized chart y_i = 1.
    remaining = list(lengths)
    n = len(remaining)
    coeff = {(0,) * n: 1}
    while max(remaining):
        i, j = sorted(range(n), key=remaining.__getitem__, reverse=True)[:2]
        assert remaining[j] > 0
        out = Counter()
        for k, v in coeff.items():
            for h, sign in [(i, 1), (j, -1)]:
                a = list(k)
                a[h] += 1
                out[tuple(a)] += v * sign
        coeff = {k: v for k, v in out.items() if v}
        remaining[i] -= 1
        remaining[j] -= 1
    law = {}
    for k, v in coeff.items():
        assert 2 * sum(k) == sum(lengths)
        law[k] = v**2 * prod(factorial(a) * factorial(b - a)
                             for a, b in zip(k, lengths))
    assert sum(law.values()) > 0
    for i, m in enumerate(lengths):
        counts = [0] * (m + 1)
        for k, z in law.items():
            counts[k[i]] += z
        assert len(set(counts)) == 1
    return law


def min_cover(vertices, edges):
    # Exhaust all smaller cardinalities before accepting a cover.
    masks = [sum(1 << v for v in edge) for edge in edges]
    for size in range(vertices + 1):
        for selected in combinations(range(vertices), size):
            c = sum(1 << v for v in selected)
            if all(c & mask for mask in masks):
                return size
    raise ValueError("empty edge")


def lift_test(order, edges):
    options = product(range(order + 1), repeat=6)
    weight = min((w for w in options if all(sum(w[v] for v in e) >= order
                                            for e in edges)), key=sum)
    lifted = []
    for e in edges:
        for g in range(order):
            t = g
            pick = []
            for v in e:
                pick.append(order * v + t)
                t = (t - weight[v]) % order
            assert any(x % order < weight[x // order] for x in pick)
            lifted.append(pick)
    assert len({tuple(e) for e in lifted}) == len(lifted)
    ordinary = min_cover(6 * order, lifted)
    assert ordinary == sum(weight)
    base = min_cover(6, edges)
    assert base * order * 3 <= 4 * ordinary  # C(3,2) = C(3,3) = 4/3.
    return base * order * 3 == 4 * ordinary


def main():
    profiles = atoms = 0
    for d in range(2, 8):
        for ell in combinations_with_replacement(range(10), d):
            if sum(ell) % 2 or not 2 * max(ell) <= sum(ell) <= 18:
                continue
            law = determinant_law(ell)
            profiles += 1
            atoms += len(law)

    families = 0
    for d in range(2, 7):
        for n in range(1, 13):
            m = n - 1
            level = (2 * m) // d + 1
            # All choices of maximal surviving heights (not sampling).
            best = min(d * level - sum(a)
                       for a in product(range(level + 1), repeat=d)
                       if sum(a) <= m)
            assert best == d * level - m
            # Check the balanced marginal at every integer threshold.
            q = 2 * m % d
            deg = [level] * q + [level - 1] * (d - q)
            assert sum(deg) == 2 * m and max(deg) <= m
            for w in range(1, n + 1):
                tail = sum(min(w, b + 1) * level * (level + 1) // (b + 1)
                           for b in deg)
                assert tail <= 2 * best * w
                if w <= level:
                    assert tail == 2 * best * w
            families += 1

    all_edges = list(product((0, 1), (2, 3), (4, 5)))
    tests = tight = 0
    for mask in range(1, 256):
        edges = [e for j, e in enumerate(all_edges) if mask >> j & 1]
        for order in (2, 3):
            tight += lift_test(order, edges)
            tests += 1
    print(f"Degree profiles: {profiles}; nonzero atoms: {atoms}")
    print(f"Staircases and balanced marginals: {families}")
    print(f"Tripartite lifts (2x2x2 bases): {tests}; tight: {tight}")


if __name__ == "__main__":
    main()
