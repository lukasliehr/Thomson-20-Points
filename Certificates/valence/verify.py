"""Four triple classes and two types of roots. Exact recheck using the N16
degree-24 Bernstein kernel. No floating point input or solver is used.
"""
from pathlib import Path
import sys,json,math
from fractions import Fraction
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'reductions'/'ref'))
from check_cross import eval_cheb, positive, sqrt_outer
from check import X,Y,Z,one,Q,gram,cheb,leg,test_box
if not __debug__: raise RuntimeError('Assertions must be enabled')
def rational(x):
    x=Fraction(x)
    return Q(x.numerator,x.denominator)
def show(q):return int(q.numerator)/int(q.denominator)
class Valence:
    def __init__(self,path):
        data=json.loads(Path(path).read_text()); self.n=n=data['n']; self.d=d=data['d']
        assert n==20 and d in (8,9)
        self.a=a=rational(data["theta"]);self.b=b=rational(data["cap"])
        assert a==Q(2736,10000) and b==Q(778,1000)
        self.gamma=Q(data["count"],2**data["scale"])
        self.mu=Q(data["angle"],2**data["scale"])
        assert self.mu>=0
        self.non=Q(455 if d==8 else 465,1000)
        self.bounds=[(a,b),(Q(-1),self.non),(Q(-1),b)]
        if d==8:
            self.pow=[Q(x,2**data["scale"]) for x in data["power"]]
            assert len(self.pow)==5 and min(self.pow)>=0
        self.count=[math.comb(d,2),d*(n-1-d),math.comb(n-1-d,2),math.comb(n-1,3)]
        assert sum(self.count)==math.comb(n,3)
        unit=2**data['scale']
        def frac(v):return Q(v,unit)
        self.C=list(map(frac,data['C']))
        assert len(self.C)==4
        self.F=[[gram(A,len(A),unit) for A in bank] for bank in data['F']]
        assert len(self.F)==2
        for bank in self.F:
            assert 1<=len(bank)<=13
            assert all(len(bank)-j<=len(M)<=2*(len(bank)-j) for j,M in enumerate(bank))
        self.Z=[gram(A,3,unit) for A in data['Z']]
        assert 1<=len(self.Z)<=24
        self.lin={key:list(map(frac,v)) for key,v in data['lin'].items()}
        assert all(1<=len(self.lin[k])<=23 for k in 'abhrosw')
        def approx(pair):
            c,e=pair
            assert e>=0 and 1<=len(c)<=25
            return list(map(frac,c)),frac(e)
        self.inv,self.err=approx(data['inverse'])
        assert len(self.inv)<=24
        self.rad=[approx(v) for v in data['radial']]
        assert len(self.rad)==3
        low=sqrt_outer(2-2*b,False)
        high=Fraction(2)
        w=1-X**2*Q(1,2); g=self.coord(w)
        q=eval_cheb(g,self.inv)
        positive(1-X**3*(q-self.err),low,high)
        positive(X**3*(q+self.err)-1,low,high)
        for k,st in enumerate(('rw','ow','ss')):
            h,ep=self.rad[k]
            f=1-(1+w)*Q(1,2)*sum(eval_cheb(g,self.lin[s]) for s in st)
            positive(f-X*(eval_cheb(g,h)-ep),low,high)
    def coord(self,t):
        return (2*t+1-self.b)*Q(1)/(1+self.b)
    def z(self,i,j,u):
        return sum(B[i][j]*p+(B[i][i]+B[j][j])*Q(1,2*(self.n-1))
            for B,p in zip(self.Z,leg(u,len(self.Z))[1:]))
    def angular(self,pole,u,v,w,flag_u,flag_v):
        a=w-u*v; b=(1-u*u)*(1-v*v)
        Qk=[one,a]
        g=self.F[0 if pole else 1]
        l,r=cheb(self.coord(u),len(g)),cheb(self.coord(v),len(g))
        out=0
        for k,B in enumerate(g):
            if k>=2:Qk.append(2*a*Qk[-1]-b*Qk[-2])
            d=len(g)-k
            h=len(B)-d
            U=l[:d]+[f*flag_u for f in l[:h]]
            V=r[:d]+[f*flag_v for f in r[:h]]
            out+=Qk[k]*sum(c*sum(x*y for x,y in zip(row,V)) for row,c in zip(B,U))
        return out
    def polynomial(self,p,side=None):
        n=self.n; k=[(0,0,2),(0,1,2),(1,1,2),(2,2,2)][p]
        variables=(X,Y,Z)
        u=[lo+(hi-lo)*w for (lo,hi),w in zip([self.bounds[t] for t in k],variables)]
        if side is not None:
            assert p==0
            lo,hi=(Q(-1),self.b) if side else (Q(-1),self.non)
            u[2]=lo+(hi-lo)*Z
        z=[self.coord(v) for v in u]
        if p==3:
            B=[Q(1,n-3)]*3
        else:
            B=[Q(1,n-2)]*2+[Q(0)]
        P=-self.C[p]
        if side is not None:
            P+=self.gamma*(side-Q(self.d,self.count[0]))-self.mu*Q(62832,10000*self.count[0])
        for j,t in enumerate(k):
            h,ep=self.rad[t]
            P+=B[j]*(eval_cheb(z[j],h)-ep)
            if t==2:
                extra=eval_cheb(z[j],[Q(0)]+self.lin['h'])
                if p==3:
                    P-=B[j]*(extra+self.z(1,1,u[j]))
                else:
                    P+=extra+self.z(1,1,u[j])-self.z(k[0],k[1],u[j])
            else:
                extra=eval_cheb(2*variables[j]-1,[Q(0)]+self.lin['ab'[t]])
                c=(n-1-self.d-int(t==1)) if k[1-j]==0 else -(self.d-int(t==0))
                P-=B[j]*(c*extra+self.z(2,t,u[j]))
        for i,j,l in [(0,1,2),(0,2,1),(1,2,0)]:
            pole=(p!=3 and l==2)
            def feature(y):
                return int((k[y]==0) if pole else (k[y]!=2))
            P-=2*self.angular(pole,u[i],u[j],u[l],feature(i),feature(j))
            for r,s in [(i,j),(j,i)]:
                if B[r]:P-=B[r]*self.angular(pole,u[r],u[r],one,feature(r),feature(r))
                name=('r' if k[r]==0 else 'o') if pole else ('s' if k[r]==2 else 'w')
                lam=self.lin[name]
                P-=(u[l]-u[i]*u[j])*eval_cheb(z[r],lam)*eval_cheb(z[s],self.inv)
                P-=self.err*sum(map(abs,lam))
        a,b,c=u
        det=1+2*a*b*c-a*a-b*b-c*c
        if side and self.d==8:
            h=Q(798,1000); r=2*(a-b);s=(Q(1556,1000)-a-b)/Q(101,100)
            mult=sum(x*y for x,y in zip(self.pow,[1,r**2,r**4,r**8,s**4]))
            P-=mult*(det-2*h*h/(1-h*h)*(1-a)*(1-b)*(1-c))
        return P,det
    def prove(self,exe,special):
        import angle
        v=sum(r*s for r,s in zip(self.C,self.count))
        print("Forbidding hull degree >=",self.d,"raw",show(v),flush=True)
        for p,m in enumerate(self.count):
            for side in ((1,0) if p==0 else (None,)):
                P,D=self.polynomial(p,side)
                mult=m if p else (self.d if side else m-self.d)
                if side:
                    loss,nodes=angle.run(special,P,D,self.mu)
                else:
                    allowance=Q([500,550,550,550][p],10**6*mult) if self.d==8 else Q(0)
                    loss,nodes=test_box([p],P+allowance,D,exe)
                    loss+=allowance
                v-=loss*mult
                print("case",p,side,"triples",mult,"boxes",nodes,"loss",show(loss*mult),flush=True)
        U=Q(150881568334,10**9)
        print("lower bound",show(v),"margin",show(v-U))
        assert v>U
        print("PASS maximum degree",self.d-1,"margin x 10^9 >=",int((v-U)*10**9))
if __name__=='__main__':
    Valence(sys.argv[3]).prove(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())
