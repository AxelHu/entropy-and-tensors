"""Exact checks for Four copies and the order of catalysts.
No dependencies. Python 3.10+; run with assertions enabled.
"""
from random import Random


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def gram(perms):
    """Polar matrix for the difference of pentagon graph exponents."""
    t = len(perms[0])
    a = [[0] * (5*t) for _ in range(5*t)]
    for i, p in enumerate(perms):
        assert sorted(p) == list(range(t))
        j = (i + 1) % 5
        for k, x in enumerate(p):
            u, v = i*t + x, j*t + perms[j][k]
            a[u][v] += 1
            a[v][u] += 1
            u, v = i*t + k, j*t + k
            a[u][v] -= 1
            a[v][u] -= 1
    return a


def zero_levels(perms):
    """Column transformations in local Smith elimination give a radical
    basis at every level. Use one bit above the Hadamard bound.
    No floating-point phase or numerical rank computations.
    """
    a = gram(perms)
    n = len(a)
    modulus = 1 << (n-4)
    work = [row[:] for row in a]
    trans = identity(n)  # each tracked vector is a column, stored as a row
    levels = set()
    valuations = []
    for k in range(n):
        best = modulus
        for i in range(k, n):
            for j in range(k, n):
                x = work[i][j]
                if x and (x & -x) < best:
                    best, pi, pj = x & -x, i, j
                    if best == 1:
                        break
            if best == 1:
                break
        if best == modulus:
            break
        valuations.append(best.bit_length()-1)
        work[k], work[pi] = work[pi], work[k]
        for row in work:
            row[k], row[pj] = row[pj], row[k]
        trans[k], trans[pj] = trans[pj], trans[k]
        inv = pow(work[k][k]//best, -1, modulus)
        for i in range(k+1, n):
            if work[i][k]:
                z = (work[i][k]//best)*inv % modulus
                work[i] = [(x-z*y) % modulus for x, y in zip(work[i], work[k])]
        for j in range(k+1, n):
            if work[k][j]:
                z = (work[k][j]//best)*inv % modulus
                work[k][j] = 0  # column k has no other nonzero entry
                trans[j] = [(x-z*y) % modulus for x, y in zip(trans[j], trans[k])]
        if best > 1:
            v = trans[k]
            av = [sum(x*y for x, y in zip(row, v)) for row in a]
            assert all(x % best == 0 for x in av)
            if sum(x*y for x, y in zip(v, av)) // best % 2:
                levels.add(valuations[-1])
    assert len(valuations) <= n-5 and sum(valuations) <= len(valuations)
    assert sum(levels) <= sum(valuations)
    return levels

# Four remaining permutations, following the identity. These were
# found by search, not assumed to minimize the replication count.
TESTS = [
    '3021 2310 0231 1203',
    '532104 345021 543210 104235',
    '3065142 1602435 5431026 6251034',
    '5074189263 5619237408 7485360219 7635894201',
    '3541690827 3658914720 2046178359 8497362510',
    '42069571a38 9617350248a 1a326084759 83452960a17',
    'a97b58d0c41263 b6a25c043d7891 5c0746b31ad298 8536c0b29d417a',
    '74h0aeg358219f6bcd 2d6bc3gha450189fe7 20ad351e7849fh6bgc 1e69fb8c052had4g73',
]


def check_probes():
    for j, text in enumerate(TESTS, start=1):
        t = text.index(' ')
        data = [list(range(t))] + [[int(x, 36) for x in part] for part in text.split()]
        assert zero_levels(data) == {j}
        print(f'{t} replicas: vanishes at level {j} only')


class M:
    """Matrices modulo a common power of two."""
    mod = 2

    def __init__(self, a):
        self.rows = [[x % M.mod for x in r] for r in a]

    def __eq__(self, b):
        return self.rows == b.rows

    def __add__(self, b):
        return M([[x+y for x, y in zip(u, v)] for u, v in zip(self.rows, b.rows)])

    def __sub__(self, b):
        return self + (-1)*b

    def __rmul__(self, a):
        return M([[a*x for x in u] for u in self.rows])

    def __mul__(self, b):
        return M([[sum(x*y for x, y in zip(u, v)) for v in zip(*b.rows)] for u in self.rows])

    @property
    def t(self):
        return M(zip(*self.rows))

    def inv(self):
        n = len(self.rows)
        a = [u + v for u, v in zip(self.rows, identity(n))]
        for j in range(n):
            k = next((i for i in range(j, n) if a[i][j] % 2), None)
            if k is None:
                return None
            a[j], a[k] = a[k], a[j]
            r = pow(a[j][j], -1, M.mod)
            a[j] = [x*r % M.mod for x in a[j]]
            for i in range(n):
                if i != j:
                    a[i] = [(x-a[i][j]*y) % M.mod for x, y in zip(a[i], a[j])]
        return M([u[n:] for u in a])

    def half(self):
        """One solution to T + T^t = self."""
        a = M([[x if j > i else x//2 if i == j else 0 for j, x in enumerate(u)]
               for i, u in enumerate(self.rows)])
        assert a + a.t == self
        return a


def block(a, b, c, d):
    return M([x+y for x, y in zip(a.rows+c.rows, b.rows+d.rows)])


def dyadic_plane(e, u):
    """Produce the even plane twist without first solving a residue isometry."""
    n = len(e.rows)
    z = 0*u
    a, g = e, u
    # The first odd exponent with unipotent reduction suffices.
    for _ in range(1 << (2*n)):
        p = a-u
        for _ in range(n.bit_length() + M.mod.bit_length()):
            if p == z:
                break
            p = p*p
        if p == z:
            break
        a, g = a*e*e, g*e
    else:
        raise AssertionError("no power found")
    y = z
    for _ in range(n * M.mod.bit_length() + 1):
        if y + y*y == a-u:
            break
        y = a-u-y*y
    assert y + y*y == a-u
    s = g.inv()
    v = block(y, -1*u, u, u+y) * block(s, z, z, s)
    assert v.t * block(2*u, u, u, 2*u) * v == block(2*e, e, e, 2*e)
    return v


def check_corners():
    rng = Random(419738)
    endpoints = 0
    trials = 0
    for k in (1, 2, 3, 4, 6, 9):
        M.mod = 2**k
        for n in range(1, 6):
            u = M(identity(n))
            zero = 0*u
            basis = block(
                block(u, zero, u, zero), block(u, u, -1*u, zero),
                block(u, zero, u, u), block(zero, -1*u, zero, zero))
            invbasis = basis.inv()
            for _ in range(12):
                while True:
                    a = M([[rng.randrange(M.mod) for _ in range(n)] for _ in range(n)])
                    e = u+a+a.t
                    b = e.inv()
                    if b is not None:
                        break
                t = zero
                for _ in range(k):
                    t = (-pow(3, -1, M.mod))*a + 2*t.t*t
                l = block(u, t, zero, u-4*t)
                assert l.t * block(4*u, u, u, u) * l == block(4*u, u, u, e)
                f = (u-4*e).inv()
                c = e*f
                # For transpose on matrices, diagonal parity of W-WCW
                # is the off-diagonal row parity of symmetric W.
                w = [[0]*n for _ in range(n)]
                for j in range(1, n):
                    w[0][j] = w[j][0] = (b.rows[j][j]-1) % 2
                w = M(w)
                endpoints += w != zero
                a = (b-u-w+w*c*w).half()
                z = zero
                for _ in range(k):
                    z = a+2*(w*c*z+z.t*c*z)
                s = f*(2*w+4*z)
                h = block(u-e*s, zero, s, u)
                p = l * h * block(e, zero, zero, u)
                assert p.t * block(4*u, u, u, u) * p == block(4*e, e, e, e)
                d = dyadic_plane(e, u)
                x = basis * block(p, 0*p, 0*p, d) * invbasis
                y = block(e, zero, zero, e)
                assert x.t*x == block(y, 0*y, 0*y, y)
                trials += 1
    assert endpoints > 0
    print(f'{trials} four-copy constructions; {endpoints} need nonzero parity correction')


if __name__ == '__main__':
    check_probes()
    check_corners()
