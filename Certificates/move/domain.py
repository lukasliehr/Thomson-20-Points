"""Exact product domains and labelled face check for the final queue."""
import ctypes as ct
from fractions import Fraction as Q
from pathlib import Path
import math, sys
import numpy as np

if not __debug__:
    raise RuntimeError("Enable assertions")
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"day"))
from maps import decode, pairs, matches
sys.path.pop(0)
rows = (ROOT/"sieve/remaining.g6").read_bytes().splitlines()
N=4096
pts = list(map(Q, (".273608",".425",".560",".675",".778")))
knots = [a+(b-a)*j/16 for a,b in zip(pts,pts[1:]) for j in range(16)] + [pts[-1]]
B=Q(".778")
H=Q(".805")**2
PAIR=np.array(pairs)
U=Q("150.881568334")


def radial_table():
    out = []
    for i in range(-N,1837):
        t=Q(i,N)
        f=math.isqrt(int((1<<52)/(2-2*t)))
        a,b=Q(1),t
        row=[f,(-b*(1<<27))//1]
        for j in range(1,6):
            a,b=b,((2*j+1)*t*b-j*a)/(j+1)
            row.append((-b*(1<<27))//1)
        out.append(row)
    data = np.array(out, dtype='<i8')
    assert abs(data).max() <= 1<<27 and data.shape==(5933,7)
    return data


def setup_check(n=64):
    global checker,basis
    checker = ct.CDLL('./rankcheck.so')
    checker.load_table.argtypes = [ct.c_char_p]
    checker.load_table(f'polar{n}'.encode())
    checker.replay.argtypes = [ct.c_char_p,ct.c_void_p,ct.c_int]+[ct.c_void_p]*4
    checker.replay.restype = ct.c_int64
    basis = radial_table()


def edge(u,v):
    return (u,v) if u<v else (v,u)


def ceiling_sqrt(a):
    assert a >= 0
    return Q(math.isqrt(int(a*10**24))+1,10**12)


class Box:
    def __init__(self,index):
        assert 1 <= index <= len(rows)
        self.index = index
        self.row = rows[index-1]
        G=self.G=decode(self.row)
        E=self.E=[(i,j) for i,j in pairs if j in G[i]]
        self.eid = {p:k for k,p in enumerate(E)}
        assert len(E)==54 and sorted(map(len,G))==[5]*12+[6]*8
        assert index in [34744,47496]
        self.pi={e:k for k,e in enumerate(pairs)}
        self.ng=[]
        self.Z=np.tile(np.array([[-N,1823]],dtype=np.int32),(190,1))
        self.con = {}
        self.opp = {}
        for i,j in E:
            a,b=sorted(G[i]&G[j])
            assert b not in G[a]
            self.opp.setdefault((a,b),[]).append((i,j))
        for i,j in pairs:
            if j not in G[i]:
                self.con[i,j] = sorted(G[i]&G[j])
        D=[[0 if i==j else 1 if j in G[i] else 20 for j in range(20)] for i in range(20)]
        for k in range(20):
            for i in range(20):
                for j in range(20):
                    D[i][j]=min(D[i][j],D[i][k]+D[k][j])
        self.D=D
        self.group=[]
        for g in matches(G,G):
            self.ng.append(np.array([self.pi[edge(g[i],g[j])] for i,j in pairs]))
            assert sorted(g)==list(range(20))
            assert all((j in G[i])==(g[j] in G[g[i]]) for i,j in pairs)
            self.group.append(np.array([self.eid[edge(g[i],g[j])] for i,j in E]))
        assert self.group

    def orbit(self, cuts, i):
        return sorted({g[i] for g in self.group if np.array_equal(cuts[g],cuts)})

    def initial(self):
        return np.tile(np.array([[0,64]],dtype='u1'),(54,1))

    def bounds(self,cuts):
        assert cuts.shape==(54,2) and cuts.dtype==np.uint8
        assert np.all(cuts[:,0]<cuts[:,1]) and cuts.max()<=64
        lo={p:max(knots[int(cuts[k,0])],Q(".29605")) for k,p in enumerate(self.E)}
        hi={p:knots[int(cuts[k,1])] for k,p in enumerate(self.E)}
        table=[]
        for p in pairs:
            i,j=p
            if p in lo:
                table.append((lo[p],hi[p]))
                continue
            c=self.con[p]
            crossing=self.opp.get(p,[])
            u=Q(".355") if not crossing else Q(".365") if len(c)>=3 else Q(".445")
            if self.D[i][j]>=3: u=Q('-0.04')
            if self.D[i][j]>=4: u=Q('-0.428')
            if self.D[i][j]>=5: u=Q("-.730")
            can=False
            l=Q(-1)
            for x,y in crossing:
                side=[edge(t,z) for t in (i,j) for z in (x,y)]
                if lo[x,y]<Q(".425") and hi[x,y]>Q(".388") and min(hi[e] for e in side)>Q(".474"):
                    can=True
                P=(1+hi[x,y])/2
                floor=2*(H-ceiling_sqrt((P-H)*(1-H)))
                # Each face has at most one weak side.
                floor=max(floor,Q(".29605")+knots[16])
                if hi[x,y]<knots[16]:floor=max(floor,2*knots[16])
                S=sum(max(floor,lo[edge(t,x)]+lo[edge(t,y)]) for t in (i,j))
                l=max(l,Q("-.726"),S*S/(8*P)-1)
            if not can:u=min(u,knots[16])
            scores=sorted([lo[edge(i,k)]+lo[edge(j,k)] for k in c],reverse=True)
            for m in range(1,len(c)+1):
                l=max(l,sum(scores[:m])**2/(2*m*(1+(m-1)*B))-1)
            table.append((l,u))
        return table

    def intervals(self,cuts):
        t=self.bounds(cuts)
        if any(l>u for l,u in t):return None
        A=np.array([[math.floor(l*N),math.ceil(u*N)] for l,u in t],dtype='<i4')
        for p in self.con:
            i=self.pi[p];A[i,0]=max(A[i,0],self.Z[i,0]);A[i,1]=min(A[i,1],self.Z[i,1])
        if np.any(A[:,0]>A[:,1]):return None
        return A

    def check(self,z,cuts,intervals=None,n=64):
        endpoints=self.intervals(cuts) if intervals is None else intervals
        if endpoints is None:return 10**40
        assert z.shape==(952,) and z.dtype==np.dtype('<i4') and z.flags.c_contiguous
        assert cuts.flags.c_contiguous and endpoints.flags.c_contiguous
        stats=np.zeros(1,dtype='<i8')
        b=checker.replay(self.row+b'\n',z.ctypes.data,n,stats.ctypes.data,cuts.ctypes.data,basis.ctypes.data,endpoints.ctypes.data)
        return b*10**9-150881568334*2**36
