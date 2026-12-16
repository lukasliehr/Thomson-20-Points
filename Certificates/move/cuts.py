"""Recheck and propagate successive graph nonedge bounds."""
from domain import *
import struct,json
def prefix(B):
    path=Path(__file__).parent.parent/'edge3'/f'w{B.index}.bin'
    buf=path.read_bytes()
    assert buf[:34]==B.row+b'\n'
    C=B.initial()
    for pos in range(34,len(buf),3811):
        i,j,k=buf[pos:pos+3]
        assert C[i,0]<k<C[i,1]
        C[B.orbit(C,i),1-j]=k
    assert all(np.array_equal(C[g],C) for g in B.group)
    return C
class Restricted(Box):
 def mates(self,i,C):
    return sorted({h[i] for h,g in zip(self.ng,self.group,strict=True) if np.array_equal(C[g],C) and np.array_equal(self.Z[h],self.Z)})
 def load(self,fn,prove,initial=None):
    C=prefix(self) if initial is None else initial.copy()
    data=Path(fn).read_bytes()
    assert data[:34]==self.row+b'\n' and (len(data)-34)%3812==0
    best=10**100;n=0
    for pos in range(34,len(data),3812):
        i,j,k=struct.unpack_from('<BBh',data,pos)
        assert i<190 and j<=1
        z=np.frombuffer(data,dtype='<i4',count=952,offset=pos+4).copy()
        p=pairs[i];G=self.mates(i,C)
        if p in self.eid:
            a=self.eid[p];assert C[a,0]<k<C[a,1]
            D=C.copy();D[a,j]=k
            if prove:m=self.check(z,D)
            for b in G:C[self.eid[pairs[b]],1-j]=k
        else:
            assert self.Z[i,0]<k<self.Z[i,1]
            h=self.Z[i,j];self.Z[i,j]=k
            if prove:m=self.check(z,C)
            self.Z[i,j]=h;self.Z[G,1-j]=k
        if prove:
            assert m>0,(pos,i,j,k,m)
            best=min(best,m)
        n+=1
    assert self.intervals(C) is not None
    if prove:print('PASS',self.index,n,'further cuts, minimum excess numerator',best,'over',10**9*2**36,flush=True)
    return C,data
 def realbox(self,C):
    return [(max(l,Q(int(a),N)),min(h,Q(int(b),N))) if e not in self.eid else (l,h)
         for e,(l,h),(a,b) in zip(pairs,self.bounds(C),self.Z,strict=True)]
if __name__=='__main__':
    setup_check()
    B=Restricted(int(sys.argv[1]))
    C,_=B.load(sys.argv[2],True)
    J=B.realbox(C)
    assert all(l<r for l,r in J)
    print('contacts',sum(l>=Q(425,1000) for l,r in J),'loose nonedges',sum(r>=Q(425,1000) for e,(l,r) in zip(pairs,J) if e not in B.eid))
