"""Consequence for order statistics from the same rational marked-orbit witness."""
from check import *
from eventproof import split
import lzma,json
def bound(mark,file,penalized_bound,cutoffs):
    orbit,q=mark
    data=json.loads(lzma.decompress(file.read_bytes()))
    assert not data.get('phase_forms') and tuple([data["marked"][0],Q(data["marked"][1])])==mark
    es=orbits[orbit]['entries']
    # The normalized polynomial uses the witness' actual pair bounds.
    ct=unpack(file)
    intervals={e:(check16.as_fraction(r['lo']),check16.as_fraction(r['hi'])) for e,r in ct.pair.items()}
    terms,shift=split(data["marked"],intervals)
    # P0 is a nonnegative polynomial on the whole orbit interval.
    # B+P is unconditional after removing the marked-member correction.
    base=penalized_bound-check16.as_fraction(shift)
    assert len(cutoffs)<=len(es)
    for k,j in enumerate(cutoffs,1):
        upper=Q(j,1000);assert upper>=q
        lo,hi=intervals[tuple(es[0])]
        assert hi>upper
        p=terms[tuple(es[0])]
        low=check16.as_fraction(shift)
        for t in range(int(q*1000),j):
            u,v=Q(t,1000),Q(t+1,1000)
            x=[check16.Q((u+v-lo-hi)/(hi-lo)),check16.Q((v-u)/(hi-lo))]
            a=check16.umono_to_cheb(check16.ucompose(p,x))
            low=min(low,check16.as_fraction(a[0]-sum(abs(v) for v in a[1:])))
        assert base+k*low>U,(k,j,float(base+k*low-U))
        print("PASS. Order statistic",k,"in orbit",orbit,"exceeds",upper,"margin",check16.dec_floor(base+k*low-U,9))

if __name__=="__main__":
    file=case/'W25.xz';mark=(25,Q('.50'))
    c,B,_=verify(file,2000,event=mark)
    bound(mark,file,B,[535,576,593,602,609,614])
    file=case/'W21.xz';mark=(21,Q('.50'))
    c,B,_=verify(file,-7,event=mark)
    bound(mark,file,B,[504,558,577])
