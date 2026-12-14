#!/usr/bin/env python3
"""Independent bitwise check of Khazaei arXiv:2608.09543, Proposition 10.

Enumerates only the 8-bit projection, never the order-2^43 group. Central
membership and intersections are computed with independent binary elimination.
"""
from collections import deque
from itertools import product as pairs_of

pairs = [(i,j) for i in range(8) for j in range(i,8) if i != j or i != 5]
z_idx = {ij:k for k,ij in enumerate(pairs)}

def f(u,v):
    return sum(1<<k for (i,j),k in z_idx.items() if (v>>i)&1 and (u>>j)&1)

def mul(a,b):
    u,x=a; v,y=b
    return u^v,x^y^f(u,v)

def inv(a):
    u,x=a
    return u,x^f(u,u)

def extend(basis,x,tag=0):
    while x:
        i=x.bit_length()-1
        if i not in basis:
            basis[i]=(x,tag)
            return None
        y,t=basis[i]; x^=y; tag^=t
    return tag

def reduce(basis,x):
    tag=0
    while x:
        i=x.bit_length()-1
        if i not in basis:
            return None
        y,t=basis[i]; x^=y; tag^=t
    return tag

def normal(gens):
    span={}
    for v,w in gens:
        for i in range(8):
            extend(span,f(v,1<<i)^f(1<<i,v))
    fibres={0:0}
    todo=deque([0])
    while todo:
        v=todo.popleft()
        for g in gens:
            u,w=mul((v,fibres[v]),g)
            if u in fibres:
                extend(span,w^fibres[u])
            else:
                fibres[u]=w
                todo.append(u)
    return span,fibres

def member(g,h):
    u,w=g; b,fib=h
    return u in fib and reduce(b,w^fib[u]) is not None

def is_subgroup(h):
    b,fs=h
    for u,v in pairs_of(fs, repeat=2):
        assert member(mul((u,fs[u]),(v,fs[v])),h)
    for u,w in fs.items():
        for i in range(8):
            assert member((0,f(u,1<<i)^f(1<<i,u)),h)

def intersect(h,k):
    a,fa=h; b,fb=k
    merged={}
    meet={}
    for v,_ in a.values():
        extend(merged,v,v)
    for v,_ in b.values():
        xm=extend(merged,v,0)
        if xm is not None:
            extend(meet,xm)
    fibres={}
    for u in fa.keys() & fb.keys():
        x=reduce(merged,fa[u]^fb[u])
        if x is not None:
            fibres[u]=fa[u]^x
    return meet,fibres

def generators(h):
    a,fs=h
    g=[(0,z) for z,_ in a.values()]
    du={}
    for u,w in fs.items():
        if extend(du,u) is None:
            g.append((u,w))
    return g

def product(h,k):
    return normal(generators(h)+generators(k))

def le(h,k):
    return all(member(x,k) for x in generators(h))

def logorder(h):
    a,fs=h
    assert len(fs)&(len(fs)-1)==0
    return len(a)+len(fs).bit_length()-1

gs=[(1<<j,0) for j in range(8)]
v=[(0,0),mul(mul(gs[1],gs[3]),gs[5]),mul(gs[1],gs[2]),gs[5],gs[4],gs[3],gs[2],gs[1],gs[0]]
tbl={'x1':['04','36'],'x2':['43','37','08'],'x3':['05','62','82'],'x4':['53','72','21'],
     'y1':['43','62','21'],'y2':['04','72','82'],'y3':['53','36','08'],'y4':['05','37','01']}
n={label:normal([mul(inv(v[int(i)]),v[int(j)]) for i,j in edges]) for label,edges in tbl.items()}
meet=lambda a,b:intersect(n[a],n[b])
n['a23']=product(meet('x2','y2'),meet('x3','y3'))
assert le(meet('x4','y4'),n['a23'])
n['x1']=product(n['x1'],meet('y1','a23'))
for i,j in ['12','34','13','24','23']:
    n['q'+i+j]=product(meet('x'+i,'y'+j),meet('x'+j,'y'+i))
n['c']=product(meet('q12','q34'),meet('q13','q24'))
n['d']=product(meet('c','q23'),meet('x4','y1'))
for sub in n.values():
    is_subgroup(sub)
r=meet('d','y4'); l=n['x1']; z=v[1]
assert member(z,r) and not member(z,l)
assert logorder(r)-logorder(intersect(r,l))==1
assert logorder(normal(gs))==43
assert len(pairs)==35
print('Normal subgroup log-orders:',{t:logorder(h) for t,h in n.items()})
print('log2 |R|, |L|, |R intersect L|:',*[logorder(h) for h in [r,l,intersect(r,l)]])
print('Confirmed: containment (24), endpoint witness, and index-two violation in an order 2^43 group')
