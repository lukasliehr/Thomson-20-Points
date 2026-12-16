"""Verify all the pilot forests independently of numerical fitting and search."""
from branches import data,Trial,Path,K,U,np,F,tighten
if not __debug__:raise RuntimeError('Run without -O')
trial=Trial(False)
leaves=0
def check(raw):
    global leaves
    D=data(raw[:33]);slots=D[0].tobytes()
    at=33
    def visit(C):
        nonlocal at
        global leaves
        tag=raw[at:at+1];at+=1
        if not tighten(C,D):assert tag==b'X';return
        if tag==b'L':
            buf=raw[at:at+1000];at+=1000
            assert len(buf)==1000
            b=F(trial.check(6,trial.rows,10,trial.coeff,slots,trial.ranks,buf,C.tobytes()),1<<42)
            assert b>U
            leaves+=1
        else:
            assert tag==b'B'
            i,z=raw[at:at+2];at+=2
            assert i<190 and C[i,0]<z<C[i,1]
            for s in (1,0):
                child=C.copy();child[i,s]=z
                visit(child)
    visit(np.tile(np.array([[0,K]],dtype='u1'),(190,1)))
    assert at==len(raw)
trees=sorted(Path('trees').glob('*.bin'))
assert trees
for tree in trees:
    i,j=map(int,tree.stem.split('-'))
    raw=tree.read_bytes()
    assert raw[:33]==Path(f'open{i}.g6').read_bytes().splitlines()[j]
    check(raw)
print('PASS',len(trees),'hull comparisons in pilot,',leaves,'checked leaves')
