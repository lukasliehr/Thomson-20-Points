"""One marked member of a pair orbit. Conditions on all labels are checked explicitly."""
from hull import *
import check16 as ck

def split(obj,bounds):
    orbit,q,terms=obj
    assert type(orbit)==int and 0<=orbit<len(orbits)
    q=Q(q)
    es=list(map(tuple,orbits[orbit]["entries"]))
    assert len(set(es))==len(es)>1
    assert set(es)=={tuple(sorted(g[i] for i in es[0])) for g in group}
    lo,hi=bounds[es[0]]
    assert lo<q<hi and all(bounds[e]==(lo,hi) for e in es)
    P=[[ck.Q(0)],[ck.Q(0)]]
    for s,weight,Y in terms:
        assert s in (0,1) and weight in (0,1)
        V,r=ck.intmat(Y,"marked member")
        for col in zip(*V):
            y=ck.ucheb_to_mono([ck.Q(v,2**r) for v in col])
            W=ck.umul(y,y)
            if weight:W=ck.umul(W,[ck.Q(1),ck.Q(0),ck.Q(-1)])
            P[s]=ck.uadd(P[s],W)
    transform=[ck.Q((q-hi)/(hi-lo)),ck.Q((q-lo)/(hi-lo))]
    err=ck.uadd(ck.ucompose(P[0],transform),P[1],-1)
    y=ck.umono_to_cheb(err)
    lo=(y[0]-sum(abs(v) for v in y[1:]))/len(es)
    return {e:[u/len(es) for u in P[0]] for e in es},lo
def augment_event(ct,obj):
    ct.event=None
    if not obj:return
    ct.event=(obj[0],Q(obj[1]))
    P,lo=split(obj,{e:(ck.as_fraction(r['lo']),ck.as_fraction(r['hi'])) for e,r in ct.pair.items()})
    if not hasattr(ct,"phase"):ct.phase={}
    for e,p in P.items():ct.phase[e]=ck.uadd(ct.phase.get(e,[]),p)
    ct.phaseloss=getattr(ct,"phaseloss",ck.Q(0))-lo
