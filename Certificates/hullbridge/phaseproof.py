"""Exact check of a split into simultaneous states of two diagonals."""
from hull import *
import check16 as ck

def parts(mode):
    raw=[(425,370),(440,398),(450,416)] if mode=='x' else [(425,370),(435,389),(440,398),(445,408),(450,416),(452,420),(454,423)]
    q=[(Q(u,1000),Q(v,1000)) for u,v in raw]
    c=Q('.455')
    for t,p in q:
        x=(1+t)/2;D=(b-x)/(1-b)
        assert 0<D<1 and 2*(x-D**2)/(1-D**2)-1>=p
    return [[(p,a),(t,z)] for (t,p),z in zip(q,[t for t,p in q[1:]]+[c])]

def layer(entry):
    e,mode,terms=entry
    e=tuple(e)
    assert e in he and mode in ('x','y')
    opp=tuple(sorted(link(e[0])&link(e[1])))
    assert len(opp)==2 and opp not in he
    A=ck.Q;domains=[(l,b),hullbox()[pairs.index(opp)]]
    assert domains[1][1]==Q('.455')
    states=parts(mode)
    P={(ax,s):[A(0)] for s in range(-1,len(states)) for ax in [0,1]}
    for axis,s,weight,Y in terms:
        assert axis in (0,1) and s in range(-1,len(states)) and weight in (0,1)
        V,r=ck.intmat(Y,"flip")
        upper=A(1)
        if axis==1 and s<0:
            lo,hi=domains[axis]
            upper=A((2*a-lo-hi)/(hi-lo))
        for col in zip(*V):
            y=ck.ucheb_to_mono([A(v,2**r) for v in col])
            W=ck.umul(y,y)
            if weight:W=ck.umul(W,[upper,upper-1,A(-1)])
            P[axis,s]=ck.uadd(P[axis,s],W)
    loss=A(0)
    for s,state in enumerate(states):
        lower=A(0)
        for axis,(u,v) in enumerate(state):
            lo,hi=domains[axis]
            transform=[A((u+v-lo-hi)/(hi-lo)),A((v-u)/(hi-lo))]
            err=ck.uadd(ck.ucompose(P[axis,-1],transform),P[axis,s],-1)
            y=ck.umono_to_cheb(err)
            lower+=y[0]-sum(abs(v) for v in y[1:])
        loss=max(loss,-lower)
    return {e:P[0,-1],opp:P[1,-1]},loss
def augment_phase(ct,extra):
    if not extra:return
    ct.phase={};ct.phaseloss=ck.Q(0)
    for row in extra:
        pp,loss=layer(row)
        for e,P in pp.items():
            r=ct.pair[e]
            assert (ck.as_fraction(r['lo']),ck.as_fraction(r['hi']))==hullbox()[pairs.index(e)]
            ct.phase[e]=ck.uadd(ct.phase.get(e,[]),P)
        ct.phaseloss+=loss
