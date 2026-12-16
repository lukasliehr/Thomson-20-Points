"""Exact empty-cap and three-neighbour certificates for the N=20 hull route.
Adapted from the N=18 valence test, with optional zero-charge pole or linear cut.
"""
from pathlib import Path
import sys,json,math
from fractions import Fraction
sys.path.insert(0,str(Path(__file__).resolve().parent/'ref'))
from general import eval_cheb, positive, sqrt_outer
from check import X,Y,Z,one,Q,gram,cheb,leg,test_box
import check
if not __debug__: raise RuntimeError('Assertions must be enabled')
def rational(x):
    x=Fraction(x)
    return Q(x.numerator,x.denominator)
def show(q):return int(q.numerator)/int(q.denominator)
class Certificate:
    def __init__(self,path):
        data=json.loads(Path(path).read_text()); self.n=n=data['n']; self.d=d=data['d']
        self.cap=n==21
        assert (n,d)==(21,0)
        self.a=a=rational(data['theta']); self.b=b=rational(data['cap'])
        assert b==Q(778,1000)
        if self.cap:
            assert a==Q(805,1000)
            self.bounds=[(Q(-1),a),(Q(-1),a),(Q(-1),b)]
        else:
            assert a==Q(69,100)
            self.bounds=[(a,b),(Q(-1),b),(Q(-1),b)]
            self.mean=rational(data['mean'])
            self.charge=Q(data['charge'],2**data['scale'])
            assert self.mean==Q(75,100) and self.charge>=0
        self.count=[math.comb(d,2),d*(n-1-d),math.comb(n-1-d,2),math.comb(n-1,3)]
        assert sum(self.count)==math.comb(n,3)
        unit=2**data['scale']
        def frac(v):return Q(v,unit)
        self.C=list(map(frac,data['C']))
        assert len(self.C)==4
        self.F=[[gram(A,len(A),unit) for A in bank] for bank in data['F']]
        assert len(self.F)==2
        check.dlim=2*(len(self.F[1])-1);assert check.dlim in (28,30,32)
        for bank in self.F:
            assert 1<=len(bank)<=17
            assert all(len(bank)-j<=len(M)<=2*(len(bank)-j) for j,M in enumerate(bank))
        self.Z=[gram(A,3,unit) for A in data['Z']]
        assert 1<=len(self.Z)<=24
        self.lin={key:list(map(frac,v)) for key,v in data['lin'].items()}
        assert all(1<=len(self.lin[k])<=23 for k in 'abhrosw')
        # A multiplier evaluated at a dummy-pole product sees a larger
        # interval than [-1,b].  T_j is positive increasing on [1,infinity).
        self.multnorm={key:sum(map(abs,v)) for key,v in self.lin.items()}
        if self.cap:
            t=self.coord(a)
            assert t>1
            u,v=Q(1),t
            bound=Q(0)
            for coeff in self.lin['w']:
                bound+=abs(coeff)*u
                u,v=v,2*t*v-u
            self.multnorm['w']=bound
        def approx(pair):
            c,e=pair
            assert e>=0 and 1<=len(c)<=check.dlim+1
            return list(map(frac,c)),frac(e)
        self.inv,self.err=approx(data['inverse'])
        assert len(self.inv)<=check.dlim
        self.rad=[approx(v) for v in data['radial']]
        assert len(self.rad)==3
        low=sqrt_outer(2-2*b,False)
        high=Fraction(2)
        w=1-X**2*Q(1,2); g=self.coord(w)
        q=eval_cheb(g,self.inv)
        positive(1-X**3*(q-self.err),low,high)
        positive(X**3*(q+self.err)-1,low,high)
        for k,st in enumerate(('rw','ow','ss')):
            if self.cap and k!=2:continue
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
    def polynomial(self,p):
        n=self.n; k=[(0,0,2),(0,1,2),(1,1,2),(2,2,2)][p]
        variables=(X,Y,Z)
        u=[lo+(hi-lo)*w for (lo,hi),w in zip([self.bounds[t] for t in k],variables)]
        z=[self.coord(v) for v in u]
        if p==3:
            B=[Q(1,n-3)]*3
        else:
            B=[Q(1,n-2)]*2+[Q(0)]
        P=-self.C[p]
        for j,t in enumerate(k):
            h,ep=self.rad[t]
            if t==2 or not self.cap:P+=B[j]*(eval_cheb(z[j],h)-ep)
            if t==0 and not self.cap:P-=B[j]*self.charge*(u[j]-self.mean)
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
                if self.cap and (pole or k[s]!=2):continue
                name=('r' if k[r]==0 else 'o') if pole else ('s' if k[r]==2 else 'w')
                lam=self.lin[name]
                P-=(u[l]-u[i]*u[j])*eval_cheb(z[r],lam)*eval_cheb(z[s],self.inv)
                P-=self.err*self.multnorm[name]
        a,b,c=u
        return P,1+2*a*b*c-a*a-b*b-c*c
    def prove(self,exe):
        v=sum(r*s for r,s in zip(self.C,self.count))
        print('auxiliary cap' if self.cap else 'three neighbours','raw',show(v),flush=True)
        for p,m in enumerate(self.count):
            if m==0:continue
            P,D = self.polynomial(p)
            allowance=Q(int(sys.argv[3]),10**9)
            assert allowance>=0
            loss,nodes=test_box([p],P+allowance,D,exe)
            loss+=allowance
            print('boxes',nodes,'loss',show(loss*m),flush=True)
            v-=m*loss
        if not self.cap:
            # The stored star multiplier uses 0.750. A mean of 0.749 suffices.
            v-=self.d*self.charge*(self.mean-Q(749,1000))
            print('after relaxing mean to 0.749',show(v))
        U=Q(150881568334,10**9)
        print('verified lower bound',show(v),'margin',show(v-U))
        assert v>U
        print('PASS excess >=',int((v-U)*10**9),'x 10^-9')
if __name__=="__main__":
    cert=Certificate(sys.argv[1])
    cert.prove(Path(sys.argv[2]).resolve())
    print('PASS all support planes above',cert.a,'hull products above',2*cert.a**2-1)
