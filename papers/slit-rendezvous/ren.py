"""Integer checks for the rendezvous problem. Uses the cut certificate."""
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "reuleaux-gaps"))
from cuts import *

def trig_moments(c,y):
    x,r=point(c),point(L-c)
    p,d=flux(x,y,False)
    q,e=flux(r,y,True)
    z=point(0)
    i=flux(z,y,False)[0]+flux(point(L),y,True)[0]
    cosine=((x[1]*(p+q)+x[0]*(d+e)//2) >> P)-i
    return moment(c,y),cosine

def away(v,t):
    x=Fraction(t)
    tol=Fraction(1,10**len(t.split('.')[1]))
    assert abs(Fraction(v,E)-x)<tol-Fraction('1e-18')

def endpoint(c, col):
    Y,w=zip(*grid(c))
    T=matrix(Y,w)
    W=[tuple((a+b)//2 for a,b in zip(trig_moments(c,x),trig_moments(c,y))) for x,y in Y]
    A,C=zip(*W)
    sh,ch=trig(c)
    for atom in [False,True]:
        if atom:
            t,u=point(c),point(L-c)
            rhs=[(kernel(x,t)+kernel(y,t)+kernel(x,u)+kernel(y,u))//2 for x,y in Y]
            ss,cc=tuple((a+b)//2 for a,b in zip(trig_moments(c,t),trig_moments(c,u)))
        else:
            rhs=None
            ss,cc=2*(S-ch),2*sh
        f=solve(T,w,rhs)
        z=[k*l >> P for k,l in zip(f,w)]
        if not atom:
            assert min(f)>0
            envelope=max((dot(z,row(point(l),Y))+dot(z,row(point(L-r),Y)))>>(Q+1)
                           for l,r in panels(c))
            assert 10000*(E-envelope)>351*E
            away(sum(z),'.368891')
            away(8*E-2*sum(k*(S+2*x[0]+x[2]) >> P for k,(x,y) in zip(z,Y)),'6.50572')
            away(E-((dot(z,row(point(0),Y))+dot(z,row(point(L),Y)))>>(Q+1)), ['-.016924','-.016919'][col])
            print('lower', display(E-envelope))
            print('mass',display(sum(z)))
            print('m',display(8*E-2*sum(k*(S+2*x[0]+x[2]) >> P for k,(x,y) in zip(z,Y))))
            print('g0',display(E-((dot(z,row(point(0),Y))+dot(z,row(point(L),Y)))>>(Q+1))))
        U=(ss*E-dot(z,A)) >> P
        V=(cc*E-dot(z,C)) >> P
        I=(sh*V-ch*U) >> P
        J=(ch*V+sh*U) >> P
        if atom:
            away(I*10**5,['4.546996','4.548666'][col])
            away(J,['.1750769','.1750769'][col])
        else:
            away(I*10**10,['3.400058','3.418109'][col])
            away(J*10**6,['8.799329','8.811842'][col])
            away(U*10**9,['3.253640','3.258267'][col])
        print('I J Phi',display(I),display(J),display(U),flush=True)
if __name__=='__main__':
    for i,a in enumerate(['.0008168','.0008171']):
        endpoint(angle(a),i)
    print('certified')
