"""Audit the new triangle weights by inserting their complete polynomials directly."""
from checked import *
import itertools
def source(idx,fn,box):
    J=setup(idx,box)
    with lzma.open(fn,'rt') as f:raw=json.load(f)
    assert not raw.get('marked') and not raw.get('phase_forms')
    ct=unpack(fn)
    assert ct.event is None and ct.sizes==[1]*20 and sorted(ct.edges)==c.pairs and len(ct.triples)==1140
    for e in c.pairs:
        l,r=J[e];p=ct.pair[e]
        assert ck.as_fraction(p['lo'])<=l<r<=ck.as_fraction(p['hi']) and not any(p['extra'])
    # Assemble the shared polynomials in the normalised edge coordinate.
    shared={e:[] for e in hull.he}
    a=ck.Q
    for edge,B in raw['edge_forms']:
        edge=tuple(edge);assert edge in shared
        M,r=ck.intmat(B,'price')
        for s in zip(*M):
            h=ck.ucheb_to_mono([a(z,1<<r) for z in s])
            shared[edge]=ck.uadd(shared[edge],ck.umul(h,h))
    incidence={e:0 for e in hull.he}
    ct.delterms={}
    one={(0,0,0):a(1)}
    H=a(805,1000)**2
    for t in ct.triples:
        E=list(itertools.combinations(t,2))
        if not set(E)<=hull.he:
            assert all(w!='cut0' for w,n,L,bits in ct.sos.get(t,[]))
            continue
        coords=[ck.linear(ct.pair[e],k) for k,e in enumerate(E)]
        area={**one};factor={**one};vol={**one}
        for z in coords:
            vol=ck.pmul(vol,z)
            ck.padd(area,ck.pmul(z,z),-1)
            factor=ck.pmul(factor,ck.padd(dict(one),z,-1))
        ck.padd(area,vol,2)
        ck.padd(area,factor,-2*H/(1-H))
        charged={}
        untouched=[]
        for w,n,L,bits in ct.sos.get(t,[]):
            if w=='cut0':
                ck.padd(charged,ck.pmul(area,ck.sos_poly(n,L,bits)))
            else:untouched.append((w,n,L,bits))
        ct.sos[t]=untouched
        for k,e in enumerate(E):
            incidence[e]+=1
            X,Y=E[k-1],E[k-2]
            # A fully expanded form of w-cw^2+dq^2 in absolute products.
            lc=min(J[X][0],J[Y][0])
            m,n=(95,48) if lc>Q('.490') else (84,52) if lc>Q('.420') else (68,56)
            assert envelope(m,n)
            c0,d0=a(m,100),a(n,1000)
            p,u,v=coords[k],coords[k-1],coords[k-2]
            def times(X,Y,t):ck.padd(phi,ck.pmul(X,Y),t)
            phi=ck.pscale(one,1-c0)
            ck.padd(phi,p,1-2*c0);ck.padd(phi,u,2*c0-1);ck.padd(phi,v,2*c0-1)
            times(p,p,-c0);times(u,u,d0-c0);times(v,v,d0-c0)
            times(p,u,2*c0);times(p,v,2*c0);times(u,v,-2*(c0+d0))
            ck.padd(charged,ck.pmul(ck.axis_poly(shared[e],k),phi))
        ct.delterms[t]=[charged]
    assert len(ct.delterms)==36 and set(incidence.values())=={2}
    val=ck.as_fraction(ck.verify(ct)['bound'])
    print('direct full face polynomials',idx,fn,ck.dec_floor(val,18),'margin',ck.dec_floor(val-U,18),flush=True)
    assert val>U
if __name__=='__main__':source(int(sys.argv[1]),sys.argv[2],sys.argv[3])
