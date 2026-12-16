"""Chebyshev moments of an additive necessary edge condition for the two faces."""
import itertools
from collections import defaultdict
from hull import *
from fractions import Fraction as Q
def add(*polys):
    r=defaultdict(int)
    for p,s in polys:
        for i,v in p.items():r[i]+=v*s
    return {i:v for i,v in r.items() if v}
def prod(p,q):
    r=defaultdict(int)
    for i,c in p.items():
        for j,d in q.items():
            for k in itertools.product(*[(u+v,abs(u-v)) for u,v in zip(i,j)]):
                r[k]+=c*d/8
    return {i:v for i,v in r.items() if v}
one={(0,0,0):Q(1)}
def ax(i,n=1):return {tuple(n if j==i else 0 for j in range(3)):Q(1)}
def pol(i,I,variant=0):
    t=[add((one,(a+b)/2),(ax(j),(b-a)/2)) for j,(a,b) in enumerate(I)]
    p=t[i]; u,v=t[(i+1)%3],t[(i+2)%3]
    w=add((one,1),(p,1),(u,-1),(v,-1))
    q=add((u,1),(v,-1))
    if variant==0:
        return add((w,1),(prod(w,w),-Q(1,3)),(prod(q,q),Q(1,16)))
    if variant==1:
        return add((w,1),(prod(w,w),-Q(1,3)),(prod(prod(q,q),prod(q,q)),Q(3,2)))
    raise ValueError(variant)
def sides(e):
    i,j=e
    for h in sorted(link(i)&link(j)):
        t=tuple(sorted((i,j,h))); E=list(itertools.combinations(t,2))
        yield t,E.index(e),E
