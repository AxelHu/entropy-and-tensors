"""Independent finite checks for Seven parties detect polarizations.
Run with ordinary Python 3.10+ (no dependencies).
"""
from itertools import product
from math import isqrt

def rank(rows):
    piv = {}
    for x in rows:
        while x:
            i = x.bit_length()-1
            if i not in piv:
                piv[i] = x
                break
            x ^= piv[i]
    return len(piv)

def unit(n):
    return [1 << j for j in range(n)]

def tr(a, n=None):
    return [sum((x >> j & 1) << i for i, x in enumerate(a))
            for j in range(n or len(a))]

def apply(a, x):
    return sum(((row & x).bit_count() & 1) << i for i, row in enumerate(a))

def mul(a, b):
    return tr([apply(a, x) for x in tr(b)])

def direct(forms):
    out = []
    for a in forms:
        m = len(out)
        out.extend(x << m for x in a)
    return out

def hyp(n):
    e = unit(2*n)
    return e[n:] + e[:n]

def graph(b, probes):
    """Pairing on each directed edge, including its transpose."""
    m = len(b)
    ell = (isqrt(8*len(probes)+1)+3)//2
    while (ell-1)*(ell-2)//2 < len(probes):
        ell += 1
    base = direct([b]*ell)
    s = unit(m*ell)
    for i in range(ell-1):
        for k in range(m):
            s[i*m+k] |= 1 << ((i+1)*m+k)
    slots = [(i,j) for j in range(2,ell) for i in range(j-1)]
    assert len(slots) >= len(probes)
    for (i,j), p in zip(slots,probes):
        for k, x in enumerate(p):
            s[i*m+k] |= x << (j*m)
    assert rank(base) == rank(s) == m*ell
    twist = mul(tr(s),base)
    pairs = {(i,j):base for i,j in
             [(0,1),(1,2),(0,3),(3,4),(4,2),(0,5),(5,6)]}
    pairs[6,2] = twist
    return pairs | {(j,i):tr(a) for (i,j),a in pairs.items()}

def homdim(src, dst):
    """Solve F_i^t B'_ij = B_ij G_j, retaining ALL 14 unknown maps."""
    n, m = len(src[0,1]), len(dst[0,1])
    def equations():
        for i, j in src:
            for k, a in enumerate(src[i,j]):
                for l, b in enumerate(tr(dst[i,j])):
                    yield (b << ((i*n+k)*m)) | (a << (7*n*m+(j*m+l)*n))
    return 14*n*m-rank(equations())

def upper_triangular():
    # A vector 1*a+2*b+4*c codes [[a,b],[0,c]]. Star interchanges a,c.
    def left(x):
        a, b, c = (x >> i & 1 for i in range(3))
        return [a, 2*a+4*b, 4*c]

    def rho(x):
        star = (x >> 2) | (x & 2) | ((x & 1) << 2)
        return direct([left(x),tr(left(star))])

    probes = [tr([apply(rho(x & 7), z) for x in unit(6)]) for z in unit(6)]
    g = graph(hyp(3),probes)
    assert homdim(g,g) == 3
    for a in range(8):
        u = direct([rho(a)]*5)
        v = direct([rho((a >> 2) | (a & 2) | ((a & 1) << 2))]*5)
        for b in g.values():
            assert mul(tr(u),b) == mul(b,v)
    print("T_2(F_2): all 8 elements and their adjoints, dimension exactly 3")

def stabilizer_tests():
    # Site basis x1,z1,x2,z2; the same two tagged positions at both ends.
    def encode(L):
        h = len(L)
        b = direct([hyp(1),hyp(1),hyp(h)])
        tag = [0,0,1,1] + [2]*h + [3]*h
        probes = [[(1 << i) if t >> j & 1 else 0 for i,t in enumerate(tag)]
                  for j in (0,1)]
        probes.append(tr([0]*4 + L + [0]*h))
        return graph(b,probes)

    def maps(L,K):
        # Brute force 256 sitewise maps; filter both image constraints.
        def span(v):
            s = {0}
            for x in v:
                s |= {y ^ x for y in s}
            return s
        a,b = span(L),span(K)
        j = direct([hyp(1)]*2)
        for x in product(range(4),repeat=4):
            u = direct([x[:2],x[2:]])
            v = mul(mul(j,tr(u)),j)
            if all(apply(u,y) in b for y in L) and all(apply(v,y) in a for y in K):
                yield u
    choices = [[], [1], [5], [1,4], [5,10]]
    for L,K in product(choices,repeat=2):
        assert 1 << homdim(encode(L),encode(K)) == len(list(maps(L,K)))
    print("25 ordered code pairs, including singular and rectangular maps")

def over_four():
    # Brute force the linear lifts and the admissible projectors on one copy.
    def times(x,y):
        a,b,c,d = x
        e,f,g,h = y
        return tuple(t % 4 for t in (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h))
    mats = list(product(range(4),repeat=4))
    count = 0
    for u,v,w in product((0,2),(1,3),(0,2)):
        B = u,v,v,w
        allowed = []
        for x in mats:
            a,b,c,d = times(B,x)
            if (2*a%4,(b+c)%4,2*d%4) == (u,v,w):
                allowed.append(x)
        assert len(allowed) == 16
        assert any(times(x,x) == x for x in allowed) == (u*w == 0)
        # Test the quadratic refinement at every vector, independently of lift.
        for x in allowed:
            a,b,c,d = times(B,x)
            for i,j in product(range(2),repeat=2):
                assert (a*i+(b+c)*i*j+d*j)%2 == (u//2*i+i*j+w//2*j)%2
        count += 1
    print(count,"forms over Z/4, complete lift and idempotent tests")

if __name__ == "__main__":
    over_four()
    upper_triangular()
    stabilizer_tests()
