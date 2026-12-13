"""Exact arithmetic for 'Duality changes the optimal information ratio ...'.

No logarithms, floating point, or external dependencies. We work with
formal coefficient vectors and integer cardinalities. The last block
counts participant types; it does not enumerate the access structure.
"""

from collections import Counter
from itertools import combinations
from math import factorial, prod


M = frozenset("abcde")
SETS = [frozenset(s) for k in range(6) for s in combinations(sorted(M), k)]
ROWS = (
    ("00000", 1), ("00110", 3), ("01001", 3), ("01100", 1),
    ("10000", 1), ("10100", 1), ("11000", 1), ("11100", 1),
)
F = {j: factorial(32 * j) for j in range(1, 13)}


def cmi(x, y, z=""):
    """I(x;y|z) as a list of signed formal entropies."""
    return [(1, x + z), (1, y + z), (-1, x + y + z), (-1, z)]


def neg(L):
    return [(-a, s) for a, s in L]


def collect(L):
    A = Counter()
    for c, S in L:
        if S:
            A[frozenset(S)] += c
    return {s: c for s, c in A.items() if c}


mmrv = (cmi("a", "b", "c") + cmi("b", "c", "a") + cmi("c", "a", "b")
        + cmi("b", "c", "d") + cmi("b", "c", "e")
        + cmi("d", "e") + neg(cmi("b", "c")))
ingleton = (cmi("d", "e", "b") + cmi("d", "e", "c")
            + cmi("b", "c") + neg(cmi("d", "e")))
pieces = (("a", "d", "b"), ("a", "d", "c"), ("a", "e", "b"), ("a", "e", "c"),
          ("b", "c", "ad"), ("b", "c", "ae"), ("a", "bc", "de"),
          ("d", "e", "a"), ("a", "e", "bcd"), ("a", "d", "bce"))
assert collect(sum((cmi(*x) for x in pieces), [])) == collect(mmrv + 3 * cmi("a", "de", "bc"))
A, J = collect(mmrv), collect(ingleton)
assert sum(A.values()) == 0
assert all(sum(c for S, c in A.items() if i in S) == 0 for i in M)
R = {M - S: c for S, c in A.items()}
assert sum(map(abs, R.values())) == 22 and sum(map(abs, J.values())) == 10
assert len(R) == 14 and len(J) == 10


def weights(S):
    projected = Counter()
    for row, count in ROWS:
        key = tuple(x for i, x in zip("abcde", row) if i in S)
        projected[key] += count
    return list(projected.values())


def cardinality(S):
    f = weights(S)
    assert sum(f) == 12
    m, r = divmod(F[12], prod(F[j] for j in f))
    assert r == 0 and m > 0
    return m


size = {S: cardinality(S) for S in SETS}
assert size[frozenset()] == 1
assert size[M] == F[12] // (F[1] ** 6 * F[3] ** 2) < 2**1046


def cut(K, expected):
    exponents = Counter()
    for S, c in K.items():
        exponents[12] += c
        for j in weights(S):
            exponents[j] -= c
    assert {j: c for j, c in exponents.items() if c} == expected
    a = prod(size[S] ** c for S, c in K.items() if c > 0)
    b = prod(size[S] ** (-c) for S, c in K.items() if c < 0)
    assert 128 * a < b


cut(R, {1: 12, 6: 3, 5: 2, 2: -1, 4: -5, 3: -6})
cut(J, {2: 2, 4: 2, 9: 2, 6: -5})
print("Projections, gluing identity, balance and both factorial cuts verified.")


N, C, q, n = 20_000, 3_000_000, 128, len(M)
L = n + n * 2**(n - 1) + 2**n
assert L == 117 and q >= max(2**n, L + 1)
assert 1046 * N + 7 * (L + 1) <= 7 * C
assert 22 * (n+1) * (L+11) < N and 10 * (n+1) * (L+11) < N


def costs(r):
    """Exact floor and ceiling of log_128(r**N), by outward rounding.

    Each endpoint (a,b) represents a * 2**b. Keep at most 128 bits
    plus a carry at each multiplication. Both endpoints certify the
    same integer part; a power of two is handled exactly.
    """
    def rounded(a, b, up):
        d = max(0, a.bit_length() - 128)
        return ((a + (2**d - 1 if up else 0)) >> d, b + d)

    def estimate(up):
        a, b = 1, 0
        for bit in bin(N)[2:]:
            a, b = rounded(a*a, 2*b, up)
            if bit == "1":
                a, b = rounded(a*r, b, up)
        return (a.bit_length() - 1 + b) // 7

    k = estimate(False)
    assert k == estimate(True)
    exact = r & (r-1) == 0 and (r.bit_length()-1)*N == 7*k
    return k, k if exact else k+1


roles, fillers = 0, 0


def role(price, quantity=1):
    global roles, fillers
    assert 1 <= price <= C
    roles += quantity
    fillers += (C - price) * quantity


role(1, 3 * L + 1)  # slopes including spare; C_t and U_t
for x in [frozenset(i) for i in M] + [M]:
    role(costs(size[x])[1] + L + 1)

lengths = []
for S in SETS:
    for T in [S | {i} for i in M - S] + [M]:
        r, remainder = divmod(size[T], size[S])
        assert remainder == 0
        k, cap = costs(r)
        role(cap + 2)
        lengths.append(k)

for i in M:
    role(2)  # constant auxiliary label
    lengths.append(costs(size[frozenset(i)])[0])
assert len(lengths) == L
for k in lengths:
    # Prices j+1 and j+2, for 1 <= j <= k.
    assert k + 2 <= C
    roles += 2*k
    fillers += 2*k*C - k*(k+1) - 3*k

m = 2*C - 1
assert m*C + 2*(C-1) + 2 == (m+2)*C
print(f"Exact optimum C={C:,}. Contexts={L}; total word length={sum(lengths):,}.")
print(f"Old roles={roles:,}; selectors={m:,}; edge/final helpers={m*C:,}; filler helpers={fillers:,}.")
print(f"Participants (excluding dealer)={roles + m + m*C + fillers:,}.")
