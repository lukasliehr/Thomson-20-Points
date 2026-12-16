"""Exact check of edge multipliers valid on the two incident hull faces together."""
from hull import *
from delaunay import sides
from math import isqrt
import check16 as ck

def envelope():
    assert b-l<Q(505,1000) and 2*(1-l)<Q(3,2)
    for k in range(505):
        # q=|u-v| in [k,k+1]/1000. A=2-u-v >= .444+q.
        # N=sqrt(A^2-q^2). Round the lower bound downward.
        A=444+k
        N=isqrt(444*(444+2*k))
        assert N*(A+N)**2 >= 8000*(k+1)**2

def add_edge(ct,e,Y):
    e=tuple(e);assert e in he
    assert len(link(e[0])&link(e[1]))==2
    V,r=ck.intmat(Y,"edge")
    assert V and len(V)<=7
    a=ck.Q; P=[]
    for col in zip(*V):
        q=ck.ucheb_to_mono([a(v,2**r) for v in col])
        P=ck.uadd(P,ck.umul(q,q))
    for t,i,E in sides(e):
        assert support(t)
        p,u,v=[ck.linear(ct.pair[E[j]],j) for j in (i,(i+1)%3,(i+2)%3)]
        w=ck.padd(ck.padd(ck.padd({(0,0,0):a(1)},p),u,-1),v,-1)
        q=ck.padd(dict(u),v,-1)
        phi=ck.padd(ck.padd(dict(w),ck.pmul(w,w),-a(1,3)),ck.pmul(q,q),a(1,16))
        ct.delterms.setdefault(t,[]).append(ck.pmul(phi,ck.axis_poly(P,i)))
def augment(ct,extra):
    if not extra:return
    envelope()
    ct.delterms={}
    for e,row in extra:
        add_edge(ct,e,row)
