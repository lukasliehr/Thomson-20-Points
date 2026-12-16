"""Check both children of every hull-edge subdivision and the exact arithmetic at every leaf."""
from pathlib import Path
import numpy as np,ctypes as ct,sys,os
if not __debug__:raise RuntimeError('Assertions required')
def init(fn='polar64'):
    global v
    v=ct.CDLL(os.environ.get("VLIB","./vcheck.so"))
    v.load_table.argtypes=[ct.c_char_p];v.load_table(fn.encode())
    v.replay.argtypes=[ct.c_char_p,ct.c_void_p,ct.c_int,ct.c_void_p,ct.c_void_p]
    v.replay.restype=ct.c_int64
def test(row,x,cuts):
    assert len(row)==33 and x.dtype==np.dtype('<i4') and x.shape==(952,) and x.flags.c_contiguous
    assert cuts.shape==(54,2) and cuts.dtype==np.uint8 and cuts.flags.c_contiguous
    stat=np.zeros(1,dtype='i8')
    n=v.replay(row+b'\n',x.ctypes.data,64,stat.ctypes.data,cuts.ctypes.data)
    return n*10**9-150881568334*2**36
def one(f,rows):
    data=f.read_bytes();row=data[:33];idx=int(f.stem)
    assert 1<=idx<=len(rows) and rows[idx-1]==row and data[33]==10
    at=34;leaves=0;least=10**100
    def visit(cuts):
        nonlocal at,leaves,least
        typ=data[at];at+=1
        if typ==76:
            x=np.frombuffer(data[at:at+3808],dtype='<i4').copy();at+=3808
            margin=test(row,x,cuts)
            assert margin>0
            least=min(least,margin);leaves+=1
        else:
            assert typ==66
            i,h=data[at:at+2];at+=2
            assert i<54 and cuts[i,0]<h<cuts[i,1]
            for j in (0,1):
                child=cuts.copy();child[i,j]=h
                visit(child)
    visit(np.tile(np.array([[0,64]],dtype='u1'),(54,1)))
    assert at==len(data)
    print('PASS',idx,'leaves',leaves,'least excess numerator',least,'denominator',10**9*2**36,flush=True)
    return row
if __name__=='__main__':
    init(sys.argv[1]);rows=Path('../sieve/remaining.g6').read_bytes().splitlines()
    for f in sys.argv[2:]:one(Path(f),rows)
