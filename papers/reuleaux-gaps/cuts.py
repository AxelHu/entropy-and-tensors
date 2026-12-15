"""Reuleaux triangle: reproducible integer certificate for the cut equations.
Only Python's standard library is used. A floating seed for Newton's method
is independently checked by exact integer sign tests. Do not run with -O.
"""
from math import isqrt, cos, pi, factorial
from fractions import Fraction
from functools import lru_cache
from decimal import Decimal as Dec, getcontext
if not __debug__:
    raise RuntimeError("Run without -O")
getcontext().prec = 62
P, Q, N = 512, 216, 96
S, E = 1 << P, 1 << Q

def arccot(m):
    return sum((-1)**j * (S // ((2*j+1)*m**(2*j+1))) for j in range(125))
H = (16*arccot(5)-4*arccot(239))//6
L = 2*H

def exact(z):
    # n! S^n P_n(z/S)
    p, q = 0, 1
    for j in range(1,N+1):
        p, q = q, (2*j-1)*z*q - ((j-1)**2*p << (2*P))
    return p, q

def nodes():
    R = 1 << (P+64)
    norms = factorial(N-1)*S**(N-1)
    rule = []
    for i in range(N):
        x = round(-R*cos(pi*(i+.75)/(N+.5)))
        for _ in range(10):
            p, q = 0, R
            for j in range(1,N+1):
                p, q = q, ((2*j-1)*x*q//R - (j-1)*p)//j
            x -= (R*R-x*x)*q//(N*(R*p-x*q))
        z = x*S//R
        assert -S+1 < z < S-1 and (not rule or rule[-1][0]+2 < z)
        assert exact(z-1)[1]*exact(z+1)[1] < 0
        p = exact(z)[0]
        assert abs(p)*10**5 > norms
        w = 2*(S*S-z*z)*norms**2//(S*N*N*p*p)
        rule.append((z,w))
    return rule
RULE = nodes()

def trig(t):
    # sin(t/2), cos(t/2), 0 <= t <= L
    u = (t*t >> (P+2))
    def series(x,k):
        total = x
        for j in range(1,64):
            x = (-u*x)//((2*j+k)*(2*j+k-1)*S)
            total += x
        return total
    return series(t//2,1), series(S,0)

# A point stores sin(t/2), cos(t/2), r(t), numerator,
# cos t, sin t and coefficients for the dot-product distance formula.
def point(t):
    s,c = trig(t)
    r = trig(L-t)[0]*2
    numerator = ((S-(r*r >> P))**2 >> (P+2))
    return (s,c,r,numerator,S-(2*s*s >> P),2*s*c >> P,
            S+(r*r >> P),2*r*c >> P,2*r*s >> P)

def square(x,y):
    return y[6] - ((x[4]*y[7]-x[5]*y[8]) >> P)

def kernel(x,y):
    d = square(x,y)
    return (y[3] << (P+Q))//(d*isqrt(d << P))

def row(x,Y):
    return [kernel(x,y)+kernel(x,z) for y,z in Y]

def panels(a):
    while a < H:
        b = min(a*4, H)
        yield a,b
        a = b

def grid(a):
    for l,r in panels(a):
        for z,w in RULE:
            t = (l+r)//2 + ((r-l)*z >> (P+1))
            yield (point(t),point(L-t)), ((r-l)*w >> (P+1))

def matrix(Y,w):
    n = len(Y)
    T = [[0]*n for _ in Y]
    for i,(x,u) in enumerate(Y):
        for j in range(i+1):
            y,v = Y[j]
            p = q = 0
            for m,b in ((x,y),(x,v),(u,y),(u,v)):
                d = square(m,b)
                den = d*isqrt(d << P)
                p += (b[3] << (P+Q))//den
                q += (m[3] << (P+Q))//den
            T[i][j] = (p*w[j] >> (P+1))
            T[j][i] = (q*w[i] >> (P+1))
    return T

def dot(x,y):
    return sum(u*v for u,v in zip(x,y))

def solve(T,w,rhs=None):
    assert min(w)*10**24 > S
    assert all(3*dot(c,w) < 2*E*t for c,t in zip(zip(*T),w))
    rhs = rhs if rhs is not None else [E]*len(w)
    f = rhs
    for j in range(400):
        g = [y-(dot(f,r) >> Q) for y,r in zip(rhs,T)]
        if max(abs(a-b) for a,b in zip(f,g))*10**58 < E:
            assert max(map(abs,f)) <= 2000*E
            return f
        f = g
    raise ArithmeticError("no sufficiently accurate approximate solution")

def flux(x,y,reflect):
    d = isqrt(square(x,y) << P)
    slope = x[5]*y[1]+x[4]*y[0]
    return (-1 if reflect else 1)*((y[2]*slope//d) >> P), d

def moment(a,y):
    x,u = point(a),point(L-a)
    p,d = flux(x,y,False)
    q,e = flux(u,y,True)
    return (2*y[0]+S-(x[1]*(d+e) >> P))//2+(x[0]*(p+q) >> P)

def display(v):
    return Dec(v)/Dec(E)

def compute(a, signs=False):
    Y,w = zip(*grid(a))
    assert len(w) <= 2600
    f = solve(matrix(Y,w),w)
    assert max(map(abs,f)) <= 2*E
    z = [k*l >> P for k,l in zip(f,w)]
    m = 8*E-2*sum(k*((S+2*x[0]+x[2])) >> P for k,(x,y) in zip(z,Y))
    Z = 3*(m+2*sum(z))
    phi = ((2*(S-trig(a)[1]) << Q) >> P) - (dot(z,[moment(a,y)+moment(a,r) for y,r in Y]) >> (P+1))
    def g(s):
        return E-((dot(z,row(point(s),Y))+dot(z,row(point(L-s),Y))) >> (Q+1))
    cosh=trig(H)[1]
    sinh=trig(H)[0]
    mc=dot(z,[(p[1]*cosh+p[0]*sinh) >> P for p,q in Y]) >> P
    value=Fraction(m+8*E,Z) + Fraction(24*phi*mc*S,Z**2*cosh)
    print('a =',Dec(a)/Dec(S),'nodes',len(w))
    print('phi =', display(phi))
    print('m =',display(m),' Z =',display(Z))
    print('M =',Dec(m+8*E)/Dec(Z),'atom =',Dec(m)/Dec(Z))
    print('energy =',Dec(value.numerator)/Dec(value.denominator))
    print('jump =',Dec(g(a))/Dec(Z),'g(0) =',display(g(0)),flush=True)
    if signs:
        assert min(f)>0
        envelope=max((dot(z,row(point(l),Y))+dot(z,row(point(L-r),Y)))>>(Q+1)
                     for l,r in panels(a))
        assert 1000*envelope < 991*E
    else:
        assert dot(list(map(abs,z)),row(point(0),Y)) < 4*E*E
    return phi,m,Z,g(a),value

def angle(v):
    return int(Fraction(str(v))*S)
if __name__ == '__main__':
    a1,m1,z1,j1,v1=compute(angle('.00041309818874436479672419697328028388246027'),True)
    a2,m2,z2,j2,v2=compute(angle('.00041309818874436479672419697328028388246028'),True)
    a3,m3,z3,j3,v3=compute(angle('1e-15'))
    diff=v3-v1
    print('difference =',Dec(diff.numerator)/Dec(diff.denominator))
    assert a1*10**51 < -14*E and a2*10**51 > 8*E
    assert 6*E < m1 < 7*E and 21*E < z1 < 22*E
    assert abs(Fraction(m1,z1)-Fraction('.2993810637204720235908239189107256774074')) < Fraction(1,10**40)
    assert abs(Fraction(j1,z1)-Fraction('.0004650981441631095933161710438836396918')) < Fraction(1,10**40)
    assert abs(v1-Fraction('.6675277364323660313219480831545299070907')) < Fraction(1,10**40)
    assert abs(v3-Fraction('.6675277364323660374118543606285365767954')) < Fraction(1,10**40)
    assert abs(diff-Fraction('6.089906277474006669705e-18')) < Fraction(3,10**40)
    print("certified")
