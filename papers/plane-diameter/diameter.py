"""Diameter problem: certify the finite set of comparisons by integers.
NumPy proposes charges; none of its floating-point values or algorithms
are used to validate the answers. Run with OPENBLAS_NUM_THREADS=1.
"""
from math import factorial, isqrt
from fractions import Fraction as F
from functools import lru_cache
import numpy as np
if not __debug__:
    raise RuntimeError("Run without -O")
S, T, Q = 10**28,10**14,10**12
pi = F(31415926535897932384626433832,S)

@lru_cache(None)
def unit(x):
    # floor angle at S and sum Taylor terms through degree 79
    a = x.numerator*S//x.denominator
    assert abs(a) <= 7*S
    s=t=0
    u,v=S,1
    for j in range(80):
        if j%2: s+=u//v
        else:   t+=u//v
        u*= -a if j%2 else a
        v*= S*(j+1)
    return t,s

def grid(j,m,a,b,c):
    angle=F(j**2,500)
    beta=(pi-angle)/6
    r = S*S//(2*unit(beta)[0])
    pts=[]
    for i,(k,k0) in enumerate(((a,c),(b,a),(c,b))):
        phi=2*pi*i/3 + angle*F(k-k0,3*m)
        u,v=unit(phi)
        n=(524+j-1)//j if j else 300
        for l in range(n):
            x,y=unit(phi+beta*F(2*l-n,n))
            pts.append(((x*S-u*r)*T//(S*S),(y*S-v*r)*T//(S*S)))
        n=(j*(m-k)+m-1)//m
        for l in range(n):
            x,y=unit(phi+2*beta+angle*F((m-k)*l,m*n))
            pts.append((r*x*T//(S*S),r*y*T//(S*S)))
    return pts

def propose(pts,lower):
    v=np.array([x+1j*y for x,y in pts])/T
    d=abs(v[None,:]-v[:,None])
    w=np.linalg.solve(d,np.ones(len(v)))
    if lower: w=np.maximum(w,0)
    w=[round(float(x)) for x in Q*w/w.sum()]
    w[w.index(max(w))]+=Q-sum(w)
    return w

def check(j,m,a,b,c):
    pts=grid(j,m,a,b,c)
    w=propose(pts,j==0)
    assert sum(w)==Q and sum(map(abs,w))<=2*Q
    y=[0]*len(w)
    for i,(u,v) in enumerate(pts):
        for l in range(i):
            x,z=pts[l]
            d=isqrt((x-u)**2+(z-v)**2)
            y[i]+=w[l]*d
            y[l]+=w[i]*d
    e=sum(a*b for a,b in zip(w,y))
    ref=F(6675276,10**7)
    if not j:
        assert min(w)>=0
        return F(e,T*Q*Q)-F(1,10**11)-ref
    return ref-F(j*j,250000)-F(1,10**11)-F(2*Q*max(y)-e,T*Q*Q)

def main():
    slack=check(0,1,1,0,0)
    assert slack>0
    print("lower slack",float(slack))
    n=0
    for j in range(1,29):
        m=(j+1)//2
        for a in range(m+1):
            for b in range(a+1):
                c=m-a-b
                if not 0<=c<=b:continue
                diff=check(j,m,a,b,c)
                assert diff>0,(j,m,a,b,c,diff)
                n+=1
                slack=min(slack,diff)
        print(j,n,'slack',float(slack),flush=True)
    assert n==292 and slack>F(1,10**7)
    print("certified",n)

if __name__=='__main__':
    main()
