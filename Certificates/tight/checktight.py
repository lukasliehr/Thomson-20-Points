"""Reconstruct the conditional boxes from certified orbit floors, expand and verify."""
from shrink import *
from check import check16,unpack,U
from eventproof import split
from math import isqrt
import lzma,json
if not __debug__:raise RuntimeError('Assertions required')
def verify(f,mode,orbit=None,milli=None):
    f=Path(f)
    intervals=stage(mode)
    ct=unpack(f)
    assert ct.event==((orbit,Q(milli,1000)) if orbit is not None else None)
    assert ct.sizes==[1]*20 and sorted(ct.edges)==pairs and len(ct.triples)==1140
    c,ts=check16.penalty_form(ct)
    c=check16.as_fraction(c)
    assert c>0
    ref=[list(map(int,r.split())) for r in (case/'reference.txt').read_text().splitlines()]
    assert len(ref)==20 and all(len(p)==3 and any(p) for p in ref)
    err=Q(0)
    for (i,j),e,(lo,hi) in zip(pairs,centers,intervals,strict=True):
        x,y=ref[i],ref[j]
        m=sum(v*w for v,w in zip(x,y))
        r=isqrt(sum(v*v for v in x)*sum(w*w for w in y))
        assert r>0
        l,h=sorted([Q(m,r),Q(m,r+1)])
        assert e-Q(1,10**11)<=l<=h<=e+Q(1,10**11)
        t=check16.as_fraction(ts[i,j])
        err+=max(abs(t-l),abs(t-h))**2
        pp=ct.pair[i,j]
        assert check16.as_fraction(pp['lo'])<=lo<=e<=hi<=check16.as_fraction(pp['hi'])
    assert err<Q(1,10**18)
    B=check16.as_fraction(check16.verify(ct)['bound'])
    print(f,'mode',mode,'penalty',c,'lower',check16.dec_floor(B,18),'margin',check16.dec_floor(B-U,18),flush=True)
    if orbit is None:
        assert B<=U
        q=(U-B)*10**12/c
        rad=Q(isqrt(q.numerator//q.denominator)+2,10**6)
        assert B>U-c*(rad-Q(1,10**9))**2
        print('Gram bound',rad,float(rad))
        return rad
    assert B>U
    data=json.loads(lzma.decompress(f.read_bytes()))
    assert not data.get('phase_forms')
    intervals={e:(check16.as_fraction(r['lo']),check16.as_fraction(r['hi'])) for e,r in ct.pair.items()}
    terms,shift=split(data["marked"],intervals)
    shift=check16.as_fraction(shift)
    es=list(map(tuple,orbits[orbit]['entries']))
    assert set(terms)==set(es) and all(terms[e]==terms[es[0]] for e in es)
    lo,hi=intervals[es[0]]
    p=terms[es[0]]
    lim=milli
    for t in range(milli,778):
        u,v=Q(t,1000),Q(t+1,1000)
        x=[check16.Q((u+v-lo-hi)/(hi-lo)),check16.Q((v-u)/(hi-lo))]
        y=check16.umono_to_cheb(check16.ucompose(p,x))
        if B-shift+check16.as_fraction(y[0]-sum(abs(v) for v in y[1:]))<=U:break
        lim=t+1
    print('PASS minimum in orbit',orbit,'strictly above',lim,'/1000')
    return lim
if __name__=='__main__':verify(sys.argv[1],*map(int,sys.argv[2:]))
