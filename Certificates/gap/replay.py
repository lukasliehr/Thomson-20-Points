"""Verify the marked-pair bands. Run from this directory after building the two C++ programs."""
from fractions import Fraction as R
from pathlib import Path
import tempfile,subprocess,sys,os,json
if not __debug__: raise RuntimeError('Use assertions')
import marked,polynomial
root=Path(__file__).resolve().parents[1]
s=root/'outer'/'separation'
sys.path.insert(0,str(s))
import check
def check_bands():
    os.chdir(s)
    U=check.candidate(20)
    assert U==R('150.881568334')
    # The outer checker covers the common separation prerequisite.
    for a,l,r in [('425','.10','.56'),('455','.19','.46')]:
        fn=root/'gap'/f'gap20_{a}.json'
        data=check.load(fn)
        theta=R(int(a),1000)
        assert data['theta']==theta and data['start']==R(l) and data['end']==R(r)
        lo=R(l)
        cost=0
        for hi,cert in data['rows']:
            cost+=check.interval(20,U,lo,hi,theta,R('0.778'),cert)
            lo=hi
        assert lo==R(r)
        print('PASS threshold',theta,'requires a common contact on',l,r,'rectangles',cost)
    os.chdir(root/'gap')
def extend(regular,pinned):
    knots=(25,50,75,100)
    with tempfile.TemporaryDirectory() as temp:
        path=Path(temp)/"coefficients"
        for k in knots:
            f=f'w{k:03}.json'
            data=check.load(f)
            assert data['t']==R(k,1000) and data['normal']==data['charge']==0
            polynomial.run(f,path)
            with path.open() as inp:
                subprocess.run([regular],stdin=inp,check=True)
    for i,j in zip(knots,knots[1:]):
        marked.run(f'w{i:03}.json,w{j:03}.json',marked.Q(i,1000),marked.Q(j,1000),0,exe=pinned)
    print('PASS threshold 17/40 requires a common contact on [1/40, 14/25]')
if __name__=='__main__':
    regular,pinned=[str(Path(s).resolve()) for s in sys.argv[1:]]
    check_bands()
    extend(regular,pinned)
