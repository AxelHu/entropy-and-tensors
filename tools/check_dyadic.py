#!/usr/bin/env python3
"""Small exhaustive checks for Dyadic lifting. No computer algebra needed."""
from collections import Counter
from itertools import product


def mixed():
    """Adjoint relative to diag(1, 2H) on Z/8 + (Z/4)^2, H hyperbolic.
    Entries below are the pairing difference: divide all but 00 by 2.
    Self-adjointness and zero mod the layer are different conditions.
    """
    unit = (0,) * 6
    four = (4, 0, 0, 0, 0, 0)
    layer = set(product((0, 4), (0, 2), (0, 2), [0], (0, 2), [0]))
    gamma, rejected = Counter(), Counter()
    residues = set()
    n = 0
    for a in (1, 3, 5, 7):
        for b, d, c, e, x, y, z, w in product(range(4), repeat=8):
            # g = [ a 2b 2d ; c x y ; e z w ].
            if (x*w-y*z) % 2 == 0:
                continue
            n += 1
            err = ((a*a+4*c*e-1) % 8, (a*b+c*z+e*x) % 4, (a*d+c*w+e*y) % 4,
                   (2*b*b+2*x*z) % 4, (2*b*d+x*w+y*z-1) % 4, (2*d*d+2*y*w) % 4)
            bad = ((err[0]+4) % 8,) + err[1:]  # target diag(5, 2H)
            assert (err in layer) == (bad in layer)
            if err in layer:
                gamma[err] += 1
                rejected[bad] += 1
                residues.add(tuple(i % 2 for i in (x, y, z, w)))
    assert len(residues) == 6
    assert set(gamma) == {u for u in layer if u[0] == 0}
    assert set(rejected) == layer-set(gamma)
    assert four in rejected and unit not in rejected
    assert all(c == gamma[unit] for c in [*gamma.values(), *rejected.values()])
    print("mixed: units, residues, approximate, errors, exact, exact for 5:",
          n, len(residues), sum(gamma.values()), len(gamma), gamma[unit], rejected[unit])


def nonbinary():
    # 1+uX+vY, X^2=2Y, XY=Y^2=0, *=identity.
    for n in (8, 16, 32, 64, 128, 256):
        gamma = Counter()
        for u, v in product(range(n), repeat=2):
            e = (2*u % n, 2*(v+u*u) % n)
            if not e[0] and e[1] % 4 == 0:
                gamma[e] += 1
        assert gamma == Counter({(0, j): 4 for j in range(0, n, 4)})
    print("nonbinary: through modulus", n, "second layer exponent", n//4)


def affine():
    # All reduced functions Z/8 -> Z/4 with cyclic linear polar;
    # multiply values by two and work in Z/8 to take halves.
    def q(p, x):
        a, b = p
        return (2*a*x + b*x*(x-1)) % 8

    def bil(p, x, y):
        return 2*p[1]*x*y % 8

    def cover(p, x):
        return [r for r in range(8) if (2*r-2*q(p, x)+bil(p, x, x)) % 8 == 0]

    def form(p, x, r, k, d):
        return (q(p, x)-r+k*r+k*k*d) % 8

    count = lifts = 0
    for a, b, c, d in product(range(4), repeat=4):
        p, w = (a, b), (c, d)
        for u, t in product((1, 3, 5, 7), range(8)):
            h = q(w, t)
            good = all((q(w, u*x+t)-q(p, x)-h) % 8 == 0 for x in range(8))
            source = [(x, r) for x in range(8) for r in cover(p, x)]
            images = [(u*x % 8, (r-bil(w, u*x, t)) % 8) for x, r in source]
            assert len(set(images)) == len(source) == 16
            for v in cover(w, t):
                check = all(s in cover(w, y) and
                            all(form(p, x, r, k, h) == form(w, y+k*t, s+k*v, k, 0)
                                for k in range(8))
                            for (x, r), (y, s) in zip(source, images))
                assert good == check
                lifts += check
            count += good
    assert lifts == 2*count
    print("affine: successful comparisons, homogeneous lifts:", count, lifts)


def integral():
    for m in range(3, 15):
        n = 1 << m
        for y in range(1, n, 2):
            for d in (1, 5, 9, 17):
                z = d*y*y-1
                if z % 8:
                    continue
                r = min(m, (z & -z).bit_length()-1) if z else m
                u = y*(1-z//2)
                assert (d*u*u-1) % (1 << (2*r-2)) == 0
                assert (u-y) % (1 << (r-1)) == 0
    print("Newton: checked all odd representatives through 2^14")


def density():
    # H = diag(1, 2^r): d=1; nonzero tangent valuations consist of
    # 1 and r+1 in addition to zeros. For r>=1 the upper left
    # entry is odd; orthogonality gives b uniquely, and d^2=a^2
    # modulo 2^(k-r) when k>r. Count all raw comparisons, not lifts.
    for r in range(1, 5):
        h = 1 << r
        prev = None
        for k in range(2, r+6):
            n = 1 << k
            units = range(1, n, 2)
            raw = 0
            image = set()
            good = {a: [d for d in units if h*(d*d-a*a) % n == 0] for a in units}
            for a in units:
                for c in range(n):
                    if (a*a + h*c*c - 1) % n:
                        continue
                    for d in good[a]:
                        b = -h*c*d*pow(a, -1, n) % n
                        assert (b*b + h*d*d - h) % n == 0
                        raw += 1
                        image.add((a % 4, b % 4, c % 4, d % 4))
            exponent = k-2 + min(k-2, 1) + min(k-2, r+1)
            assert raw == len(image) << exponent
            if k > r+3:
                assert image == prev
            prev = image
        print("density: r, last level, image at 4, raw:", r, k, len(prev), raw)


if __name__ == "__main__":
    mixed()
    nonbinary()
    affine()
    integral()
    density()
