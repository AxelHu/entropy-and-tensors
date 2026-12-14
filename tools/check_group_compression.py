"""Small exact checks for group compression. Standard library only.

Test conjugation-invariant subgroup families (not all automorphisms) on
finite groups. Exponentiate the scores to avoid floating point arithmetic.
Also check the leading commutator in the sharp cyclic examples.
"""
from fractions import Fraction
from itertools import permutations, product
from math import prod


def check(name, elts, op):
    elts = list(elts)
    ind = {x: i for i, x in enumerate(elts)}
    n = len(elts)
    m = [[ind[op(x, y)] for y in elts] for x in elts]
    e = list(range(n))
    assert m[0] == [row[0] for row in m] == e
    iv = [row.index(0) for row in m]
    assert all(m[iv[x]][x] == 0 for x in e)
    assert all(m[x][m[y][z]] == m[m[x][y]][z] for x in e for y in e for z in e)
    cj = [[m[m[x][y]][iv[x]] for y in e] for x in e]
    comm = [[m[cj[x][y]][iv[y]] for y in e] for x in e]
    cp = Fraction(sum(row.count(0) for row in comm), n*n)

    def gen(gens):
        gens = set(gens)
        s, todo = {0}, [0]
        while todo:
            x = todo.pop()
            for a in gens:
                y = m[x][a]
                if y not in s:
                    s.add(y)
                    todo.append(y)
        return frozenset(s)

    def orbit(h):
        return frozenset(frozenset(row[x] for x in h) for row in cj)

    one = frozenset([0])
    top = frozenset(e)
    subs, stack = {one: ()}, [one]
    while stack:
        v = stack.pop()
        for x in top - v:
            gs = subs[v] + (x,)
            w = gen(gs)
            if w not in subs:
                subs[w] = gs
                stack.append(w)

    def layer(h, d):
        l = h
        for _ in range(d-1):
            l = gen(comm[x][y] for x in l for y in h)
        return l

    seen = set()
    inequalities = tests = 0
    for h in subs:
        if h in seen:
            continue
        fam = orbit(h)
        seen.update(fam)
        for d in [3, 4]:
            # Here exp(m * f(U)) for the degree-d score; m is orbit size.
            scores = {u: Fraction(prod(len(u & k) for k in fam)**d,
                                  len(u)**((d-1)*len(fam))) for u in subs}
            mx = max(scores.values())
            u = min((v for v in subs if scores[v] == mx), key=len)
            assert len(orbit(u)) == 1
            assert n//len(u) <= (n//len(h))**d
            for a in subs:
                if scores[a] == mx:
                    assert u <= a
                for b in subs:
                    assert scores[a]*scores[b] <= mx*scores[a & b]
                    inequalities += 1
            if layer(h, d) == one:
                tests += 1
                assert layer(u, d) == one
                for k in range(2, d):
                    assert (len(layer(u, k))//len(layer(u, k+1)))**(d-k) <= len(layer(h, k))**d
    price = min(n * len(layer(h, 2)) // len(h) for h in subs if layer(h, 3) == one)
    assert price*cp**6 <= 1
    print(name, "subgroups", len(subs), "intersections", inequalities,
          "laws", tests, "cp", cp, "min class-two price", price)


def compose(a, b):
    return tuple(a[x] for x in b)


def affine3():
    # F_3^2 acted on by Q8. Matrices are in row-major order.
    vs = list(product(range(3), repeat=2))

    def act(a, v):
        x, y = v
        return ((a[0]*x+a[1]*y) % 3, (a[2]*x+a[3]*y) % 3)

    def mul(a, b):
        c, d = act(a, b[::2]), act(a, b[1::2])
        return c[0], d[0], c[1], d[1]

    i, j = (0,1,2,0), (1,1,1,2)
    q = [(1,0,0,1), i, j, mul(i,j)]
    q += [tuple(-x % 3 for x in a) for a in q]

    def op(a, b):
        v, x = a
        w, y = b
        return tuple((s+t) % 3 for s, t in zip(v, act(x, w))), mul(x, y)

    check("affine-Q8", product(vs, q), op)


def triangular4():
    coords = [(i,j) for i in range(4) for j in range(i+1,4)]

    def op(a,b):
        x,y = dict(zip(coords,a)),dict(zip(coords,b))
        return tuple((x[i,j]+y[i,j]+sum(x[i,k]*y[k,j] for k in range(i+1,j))) % 2
                     for i,j in coords)
    check("UT4(2)", product(range(2), repeat=6), op)


def cycle(d):
    # Degree-j paths indexed by starting vertex. Compare the degree-d term.
    v = [1] + [0]*(d-1)
    for j in range(1,d):
        w = [int(i == j) for i in range(d)]
        v = [(v[i]*w[(i+j) % d] - w[i]*v[(i+1) % d]) % 3 for i in range(d)]
    assert v == [1] + [0]*(d-2) + [2]
    assert all({(i+j) % d for j in range(d)} == set(range(d)) for i in range(d))


if __name__ == "__main__":
    for n in [3,4]:
        check("S"+str(n), permutations(range(n)), compose)
    affine3()
    triangular4()
    for d in range(2,65):
        cycle(d)
    print("cyclic paths: d=2..64")
