#!/usr/bin/env python3
"""Small exact tensor-corner checks. Standard library only; not proof input."""
from itertools import product


def check(name, q, add, mul, witness=None):
    """Free rank two on each side. Vectors are pairs, tensors are row-major."""
    r = range(q)
    vectors = tuple(product(r, repeat=2))

    def vadd(x, y):
        return tuple(add(a, b) for a, b in zip(x, y))

    def scale(t, x):
        return tuple(mul(t, u) for u in x)

    def extend(u, x):
        return frozenset(vadd(y, z) for y in u for z in {scale(t, x) for t in r})

    def span(n, gens):
        u = frozenset({(0,) * n})
        for x in gens:
            if x not in u:
                u = extend(u, x)
        return u

    def gens(L):
        u = frozenset({(0, 0)})
        for x in sorted(L):
            if x not in u:
                yield x
                u = extend(u, x)
        assert len(u) == len(L)

    def enumerate_modules():
        z = frozenset({(0, 0)})
        seen, todo = {z}, [z]
        for u in todo:
            for v in vectors:
                if v not in u:
                    w = extend(u, v)
                    if w not in seen:
                        seen.add(w)
                        todo.append(w)
        return todo

    modules = enumerate_modules()
    # A preimage under scalar multiplication is a submodule. By bilinearity
    # we need only the pairs formed by generators of these preimages.
    pre = {(i, t): tuple(gens([x for x in vectors if scale(t, x) in u]))
           for i, u in enumerate(modules) for t in r}
    outer = {(x, y): tuple(mul(a, b) for a in x for b in y)
             for x in vectors for y in vectors}
    if witness:
        a, b = witness
        block = span(2, [(a, 0), (b, a)])
        assert block in modules
        special = (b, a, a, 0)
        detector = {add(mul(t, a), mul(z, b)) for t in r for z in r if z % 2 == 0}
    primitive = set(x for x in vectors if 1 in {add(mul(a, x[0]), mul(b, x[1]))
                                                 for a, b in vectors})
    bad_profile = []
    for u in modules:
        coeff = {a for y in u for a in y}
        if not any(all(scale(a, x) in u for a in coeff) for x in primitive):
            bad_profile.append(u)
    bad_kernel = bad_square = 0
    for i, u in enumerate(modules):
        columns = [(a, c, b, d) for (a, b), (c, d) in product(u, repeat=2)]
        for j, v in enumerate(modules):
            actual = {m for m in columns if m[:2] in v and m[2:] in v}
            gate = span(4, (scale(t, outer[x, y]) for t in r
                            for x in pre[i, t] for y in pre[j, t]))
            assert gate <= actual
            if gate != actual:
                bad_kernel += 1
                if i == j:
                    bad_square += 1
            if witness and i == j and u == block:
                assert special in actual - gate
                assert all(m[0] in detector for m in gate)
                assert special[0] not in detector
    n = len(modules)
    print(f'{name}: {n} submodules; kernel failures {bad_kernel}/{n*n}, '
          f'repeated {bad_square}/{n}, profile failures {len(bad_profile)}/{n}')
    return n, bad_kernel, bad_square, len(bad_profile)


def dual_mul(a, b):
    # F2[u,v]/(u,v)^2: 1=001, u=010, v=100.
    return ((a & 1) * b) ^ ((b & 1) * (a & 6))


if __name__ == '__main__':
    for q in (4, 8):
        result = check(f'Z/{q}', q, lambda a, b: (a+b) % q, lambda a, b: a*b % q)
        assert result == (15 if q == 4 else 37, 0, 0, 0)
    result = check('F2[u,v]/(u,v)^2', 8, int.__xor__, dual_mul, (2, 4))
    assert result == (101, 743, 17, 41)
