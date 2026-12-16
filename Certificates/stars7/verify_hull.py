"""Exact affine count checks for spherical Thomson configurations.
Adapted from N16/Certificates/Reference/smaller/bounds/check_faces.py.
Pass the witness, the Bernstein executable, loss in billionths, and the maximum V.
"""
from pathlib import Path
import math,sys,json
sys.path.insert(0,str(Path(__file__).parent/'ref'))
from general import eval_cheb, positive, sqrt_outer
import check
from check_stats import X,Y,Z,one,Q,leg,cheb,test_box
import check_faces
from fractions import Fraction
def display(x):return int(x.numerator)/int(x.denominator)
def rat(s):
    v=Fraction(s)
    return Q(v.numerator,v.denominator)
class Face(check_faces.Face):
    def __init__(self,path):
        data=json.loads(Path(path).read_text())
        self.n=data["n"]
        self.dmax=data.get('dmax',6)
        assert self.dmax in (5,6,7)
        assert self.n in (16,17,18,20)
        self.C=math.comb(self.n,3)
        a,b=rat(data['theta']),rat(data['cap'])
        assert a==Q(2736,10000) and b==Q(778,1000)
        assert self.dmax==7 and self.n==20
        def frac(v):return Q(v,1<<data['scale'])
        self.spokes=list(map(frac,data['spokes']))
        self.face=list(map(frac,data['face']))
        self.cnt=list(map(frac,data['cnt']))
        assert len(self.face)==5 and min(self.face)>=0 and len(self.spokes)==11 and len(self.cnt)==2
        self.kmax=len(data['roots'])-1
        assert self.kmax == 16
        check.dlim=2*self.kmax
        self.delaunay=list(map(frac,data['delaunay']))
        assert len(self.delaunay)==36 and min(self.delaunay)>=0
        self.approx={}
        g=(2-X**2-a-b)*Q(1)/(b-a)
        low=sqrt_outer(2-2*b,False)
        high=sqrt_outer(2-2*a,True)
        for m in (1,3,5,7):
            rec=data['recip'][str(m)]
            coef=list(map(frac,rec['h']))
            e=frac(rec['e'])
            assert 0<=e<=Q(1,10**5) and 1<=len(coef)<=26
            H=eval_cheb(g,coef)
            positive(1-X**m*(H-e),low,high)
            positive(X**m*(H+e)-1,low,high)
            self.approx[m]=coef,e
        self.box=check_faces.BOX=[(Q(-1),Q(455,1000)),(a,b)]
        super().__init__(path)
        assert len(self.U)==len(self.st)==2
    def polynomial(self, j):
        a, b, c, d = self.linear
        P = (
            -self.c
            + a * Q(j, self.n-2)
            + b * int(j == 3)
            + c * (j * (j - 1) // 2)
            + d * Q(1, self.C)
        )
        P+=self.cnt[0]*(Q(j,18)-Q(54,1140))+self.cnt[1]*(int(j==3)-Q(36,1140))
        slots = []
        coords = []
        for i, x in enumerate((X, Y, Z)):
            edge = int(i >= 3 - j)
            lo, hi = self.box[edge]
            t = lo + (hi - lo) * x
            y = 2 * x - 1
            coords.append(y)
            u = (t, edge, cheb(y, self.kmax))
            slots.append(u)
            h, q, ep, er = self.U[edge]
            A = eval_cheb(y, h) - ep - 2 * self.kernel(u, u, one)
            A -= 2 * sum(z * p for z, p in zip(self.Z, leg(t, len(self.Z))[1:]))
            P += A * Q(1, self.n-2)
            if edge:
                P+=eval_cheb(y,self.spokes)*(Q(2,18)-int(j==3))
            others = j - edge
            weights = {
                "min": Q(2 * (edge - 4), self.n-2) + others,
                "max": Q(2 * (self.dmax - edge), self.n-2) - others,
                "common": Q(2, self.n-2) - int(others == 2),
            }
            for name, mult in weights.items():
                F = self.factors.get(str(edge) + name)
                if F is None:
                    continue
                V = u[2][: len(F)]
                P -= mult * sum(
                    v * sum(w * c for w, c in zip(V, row)) for v, row in zip(V, F)
                )
        for i in range(3):
            h = (i + 1) % 3
            w = slots[(i + 2) % 3][0]
            P -= 2 * self.kernel(slots[i], slots[h], w)
            for x, y in ((i, h), (h, i)):
                st = self.st[slots[x][1]]
                _, q, _, er = self.U[slots[y][1]]
                P += (
                    (w - slots[i][0] * slots[h][0])
                    * eval_cheb(coords[x], st)
                    * eval_cheb(coords[y], q)
                )
                P -= sum(map(abs, st)) * er
        u, v, w = [x[0] for x in slots]
        D = 1+2*u*v*w-u*u-v*v-w*w
        if j==3:
            h=Q(798,1000)
            a,b,c=[2*x-Q(106,100) for x in (u,v,w)]
            R=D-2*h*h/(1-h*h)*(1-u)*(1-v)*(1-w)
            s=((Q(2334,1000)-u-v-w)/Q(152,100))**4
            J=[1,a*a+b*b+c*c,a**4+b**4+c**4,(a-b)**4+(b-c)**4+(c-a)**4,s]
            P-=R*sum(q*r for q,r in zip(self.face,J))
            # On hull triples, chi=(1+t-x-y) f(x) f(y) lies in [-1,1].
            # Raise the two radial factors to odd powers before interpolation.
            for i,t in enumerate([u,v,w]):
                x=slots[(i+1)%3][0]; y=slots[(i+2)%3][0]
                z=(Q(778,1000)-t)/Q(5044,10000)
                B,A,C=[sum(q*z**k for k,q in enumerate(self.delaunay[j:j+12])) for j in (0,12,24)]
                A+=C*(1-z)
                for m,wgt in ((1,Q(1)),(3,Q(-1)),(5,Q(3,5)),(7,Q(-1,7))):
                    coef,e=self.approx[m]
                    M=eval_cheb(coords[(i+1)%3],coef)
                    N=eval_cheb(coords[(i+2)%3],coef)
                    # f(x) > 4/5. Relative errors are at most d in each factor.
                    d=e*Q(5,4)**m
                    E=d*(2+d)
                    U=(1+t-x-y)**m*M*N
                    if m==1:P-=B*(U+E)
                    P-=A*(wgt*U+abs(wgt)*E)
        return P,D
    def checked(self,exe,preloss=Q(0),weighted=False):
        allowances=preloss if isinstance(preloss,list) else [preloss]*4
        assert len(allowances)==4 and min(allowances)>=0
        raw=self.C*self.c-self.n*sum(self.Z)
        losses=[]
        for j in range(4):
            P,D=self.polynomial(j)
            v,n=test_box([j],P+allowances[j],D,exe)
            print("  subdivisions",n,"per-triple loss",v,flush=True)
            losses.append(v+allowances[j])
        a,b,c,d=self.linear
        if weighted:
            # The four multiplicities are C-(n-2)m+W-T, (n-2)m-2W+3T, W-3T and T.
            l0,l1,l2,l3=losses
            a+=(self.n-2)*(l1-l0)
            b+=-l0+3*l1-3*l2+l3
            c+=l0-2*l1+l2
            loss=l0
        else:
            loss=max(losses)
        B=raw-self.C*loss
        # E + (a+2b+10c)m + b H + c V + d - (4n-8)b - 15n c >= B
        U=Q({16:92911655303,17:106050404829,18:120084467448,20:150881568334}[self.n],10**9)
        cm=a+2*b+10*c
        rhs=B-U-d+(4*self.n-8)*b+15*self.n*c
        print("raw",display(raw),"constant loss",display(self.C*loss),"weighted",weighted,"bound",B)
        alpha=max(abs(cm),abs(b),abs(c))
        assert alpha>0
        print("checked: %g m %+g H %+g V >= %.9f" % tuple(display(t/alpha) for t in (cm,b,c,rhs)), flush=True)
        return cm,b,c,rhs

if __name__=="__main__":
    f=Face(sys.argv[1])
    p,q,r,b=f.checked(Path(sys.argv[2]).resolve(),preloss=Q(int(sys.argv[3]),10**9),weighted=True)
    # Here T=36, m=54 so H=0. Only V is free.
    assert r<0
    assert p==0 and q==0 and r==-Q(2861204983258,1<<49)
    assert Q(5919,1000)*r < b
    maximum=int(sys.argv[4])
    print("V <=",display((b-54*p)/r))
    assert 54*p+r*(maximum+1)<b
    print("PASS n4+n7 <=",maximum)
