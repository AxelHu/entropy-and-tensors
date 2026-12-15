#!/usr/bin/env python3
"""Interval checks for the oscillation lemma; only Python integer arithmetic."""
from math import isqrt, factorial

if not __debug__:
    raise RuntimeError("Run without -O")

B = 10**18


class I:
    def __init__(self, a, b=None):
        if b is None:
            a, b = a*B, a*B
        assert type(a) is int and type(b) is int and a <= b
        self.a, self.b = a, b

    def __add__(x, y):
        y = iv(y)
        return I(x.a+y.a, x.b+y.b)

    __radd__ = __add__

    def __neg__(x):
        return I(-x.b, -x.a)

    def __sub__(x, y):
        return x + (-y)

    def __rsub__(x, y):
        return y + (-x)

    def __mul__(x, y):
        y = iv(y)
        p = (x.a*y.a, x.a*y.b, x.b*y.a, x.b*y.b)
        return I(min(p)//B, -(-max(p)//B))

    __rmul__ = __mul__

    def __truediv__(x, y):
        y = iv(y)
        assert y.a > 0
        return x*I(B**2//y.b, -(-B**2//y.a))

    def __pow__(x, n):
        assert n >= 0 and type(n) is int
        r = I(1)
        for _ in range(n):
            r = r*x
        return r

    def sqrt(x):
        assert x.a >= 0
        return I(isqrt(B*x.a), isqrt(B*x.b)+1)

    def inside(x, a, b):
        return x.a >= iv(a).b and x.b <= iv(b).a

    def halves(x):
        c = (x.a+x.b)//2
        return I(x.a, c), I(c, x.b)


def iv(x):
    return x if type(x) is I else I(x)


# Elementary enclosure of pi/3, e.g. from Machin's identity.
L = I(1047197551196597746, 1047197551196597747)
half = I(1)/2


def series(x, parity):
    # cos (0), sinc (1), |x| <= 2; alternating decreasing tail.
    assert x.inside(-2, 2)
    t = -x*x
    y = I(0)
    for i in reversed(range(14)):
        y = y*t + I(1)/factorial(2*i+parity)
    return y + I(0, 1) * 1000  # 2^28 / 28! < 10^-15


def cos(x):
    return series(x, 0)


def sinc(x):
    return series(x, 1)


def sin(x):
    return x*sinc(x)


def radius(t):
    return 2*sin((L-t)/2)


def kernel(s, t):
    r = radius(t)
    d = (2*sin(t/2))**2 + 4*r*sin(s/2)*sin((s+t)/2)
    if d.a <= 0:
        raise ZeroDivisionError
    k = (2*sin(t/2)*sin(L-t/2))**2 / (d*d.sqrt())
    a = r*sin(s+t/2)/d
    return k, 3*a*k, (15*a**2 - 3*r*cos(s+t/2)/d)*k


def rest(s, t, i):
    return (kernel(s, L-t)[i] + (-1)**i *
            (kernel(L-s, t)[i]+kernel(L-s, L-t)[i]))


def weight(t):
    return ((3*radius(t)*sin(L-t/2)**2)/(2*sinc(t/2)**2) +
            t**2*rest(I(0), t, 1))/2


def check(t, q):
    # A = t^2 P(t)
    x = t*q
    a, b = weight(t), weight(x)
    if min(a.a, b.a) <= 0 or not a.inside(I(1)/5, I(3)/5):
        return False
    # t^3 K''(qt,t), without small denominators
    r = radius(t)
    u = q+half
    d = sinc(t/2)**2 + r*q*(1+q)*sinc(x/2)*sinc((x+t)/2)
    j = (sinc(t/2)*sin(L-t/2))**2/(d*d.sqrt())
    j = j*(15*(r*u*sinc(u*t)/d)**2 - 3*r*cos(u*t)/d)
    j = (j+t**3*rest(x, t, 2))/(4*a)
    if not j.inside(-half, I(5)/4):
        return False
    # W(t,qt)/(qt P(qt))
    d = q**2*sinc(x/2)**2 + radius(x)*(1+q)*sinc(t/2)*sinc((x+t)/2)
    c = sin(L-x/2)**2/sinc(x/2)
    e = q**3*(sinc(x/2)*sin(L-x/2))**2/(d*d.sqrt())
    y = (c-e+x*(rest(I(0), x, 0)-rest(t, x, 0)))/(2*b)
    return y.inside(0, 1)


def certify(t, q, n):
    assert n < 30
    try:
        if check(t, q):
            return 1
    except ZeroDivisionError:
        pass
    return sum(certify(u, v, n+1) for u in t.halves() for v in q.halves())


if __name__ == '__main__':
    print('boxes verified:', certify(I(0, (L/2).b), I(0, B), 0))
