"""Independent, exact right-quotient checks for both index-two examples."""
from itertools import product


def check(modulus, multiplier, sizes, inputs):
    def mul(x, y):
        a, i = x
        b, j = y
        return (a + multiplier**i * b) % modulus, i ^ j

    def inv(x):
        a, i = x
        return (-multiplier**i * a) % modulus, i

    def quotients(S):
        return {mul(x, inv(y)) for x in S for y in S}

    assert multiplier**2 % modulus == 1
    X, Y, Z = [
        set(product([a % modulus for a in B], range(2))) for B in inputs
    ]
    assert (len(X), len(Y), len(Z)) == sizes
    A, B, C = map(quotients, (X, Y, Z))
    trials = 0
    for x, y in product(A, B):
        z = inv(mul(x, y))
        if z in C:
            assert x == y == z == (0, 0)
        trials += 1
    T = len(X) * len(Y) * len(Z)
    assert 3 * T > 4 * (2 * modulus)
    print("order", 2 * modulus, "sizes", sizes, "product", T, "pairs checked", trials)


if __name__ == "__main__":
    check(110, 21, (10, 8, 4), (range(5), [21*v-2 for v in range(4)], [-6, -1]))
    q = 7
    first = (q, q**2, 1)
    other = (1, q, q**2)
    check(q**6-1, q**3, (70, 70, 70), [
        [a*u + q**3*b*v for u in range(q) for v in range(1, q-1)]
        for a, b in zip(first, other)
    ])
