"""Directed control tables for triangular faces and one-dimensional edges."""
from fractions import Fraction as Q
import sys,math,time
from pathlib import Path
import numpy as np
from itertools import combinations_with_replacement,permutations,product
from flint import arb as A,ctx
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'sieve'))
from table import bernstein,table
sys.path.pop(0)
if not __debug__: raise RuntimeError("Enable assertions")
ctx.prec=100
assert 6746518852 < A.pi()*(1<<31) < 6746518853
S=1<<24
D=6
A0=Q(273608,10**6);B=Q(778,1000);H=Q(805,1000);R0=2*H*H/(1-H*H)
pts=[A0,Q(425,1000),Q(56,100),Q(675,1000),B]
def knots(n):
    assert n%4==0
    return [l+(r-l)*Q(j,n//4) for l,r in zip(pts,pts[1:]) for j in range(n//4)]+[B]
def fl(z):return int(z.lower().floor().unique_fmpz())
def ce(z):return int(z.upper().ceil().unique_fmpz())
def trig(n):
    # For each upper-left vertex: three angles, R. Each cell has
    # a support error and three positive and three negative angle losses.
    x=[A(str(u)) for u in knots(n)]
    xs=[A((a+b)/2,(b-a)/2+A('1e-25')) for a,b in zip(x,x[1:])]
    assert all(t.contains(a) and t.contains(b) for t,a,b in zip(xs,x,x[1:]))
    dx=[(b-a)*(b-a) for a,b in zip(x,x[1:])]
    q=A(str(R0))
    arr=np.zeros((n+1,n+1,n+1,16),dtype='i4')
    det=np.zeros((n+1,n+1,n+1),dtype='i4')
    def power(t,p):
        w=A(1)
        for i in range(p):w*=t
        return w
    def val(t):return 1/(2-2*t).sqrt()
    bb=A(str(B));step=1/(bb-A(str(A0)))
    for ijk in combinations_with_replacement(range(n+1),3):
        a,b,c=y=[x[i] for i in ijk]
        d=1-a*a-b*b-c*c+2*a*b*c
        r=ce((d-q*(1-a)*(1-b)*(1-c))*S)
        f=fl(d*S)
        h=[]
        if f>0:
            for j,u in enumerate(y):
                v,w=y[j-2],y[j-1]
                ang=((u-v*w)/((1-v*v)*(1-w*w)).sqrt()).acos()*S
                lo=fl(ang);assert lo<=ce(ang)<=lo+2
                h.append(lo)
        else:h=[0]*3
        terms=[]
        for j,u in enumerate(y):
            v,w=y[j-2],y[j-1]
            z=(bb-u)*step
            co=(1+u-v-w)*val(v)*val(w)
            terms.append([ce(S*power(z,k)*co) for k in (1,3,5,7)])
        for perm in permutations(range(3)):
            i,j,k=map(ijk.__getitem__,perm)
            arr[i,j,k]=[h[perm[0]],h[perm[1]],h[perm[2]],r]+sum((terms[k0] for k0 in perm),[])
            det[i,j,k]=f
    err=np.full((n,n,n,19),-1,dtype='i4')
    zz=knots(n)
    for ijk in combinations_with_replacement(range(n),3):
        i,j,k=ijk
        # Each weak edge lies in two triangles whose other edges are strong.
        # If both variables lie exactly at the breakpoint a separate strong cell covers the point.
        if j<n//4:continue
        if zz[j]+zz[k]>Q("1.53") or zz[i+1]<=Q(".29605"):continue
        loss=ce((dx[i]+dx[j]+dx[k])*S/4)
        if int(arr[i:i+2,j:j+2,k:k+2,3].max())+loss<0:continue
        f=int(det[i:i+2,j:j+2,k:k+2].min())
        assert f>0
        # det is separately concave. [f/S,1] encloses it.
        inv=(A(f)/S).sqrt()**-1
        L=[];U=[];terms=[]
        for r in range(3):
            a,b,c=ijk[r],ijk[r-2],ijk[r-1]
            u,v,w=xs[a],xs[b],xs[c]
            p=[(v*w-u)*inv**3*dx[a]]
            for y,z,k0 in [(v,w,b),(w,v,c)]:
                d=1-y*y
                p.extend([(2*y*z-u*(1+y*y))/d**2*inv*dx[k0],(z-u*y)*(y-u*z)/d*inv**3*dx[k0]])
            # Only positive second derivatives can lower the interpolant.
            U.append(ce(sum(max(A(0),u.upper()) for u in p)*S/8)+2)
            L.append(ce(sum(max(A(0),-u.lower()) for u in p)*S/8)+2)
            # Interpolation error of -cos(chord angle) * z^k
            loss_d=[]
            L0=1+u-v-w;fv,fw=val(v),val(w)
            z=(bb-u)*step
            for k0 in (1,3,5,7):
                aa=2*k0*step*power(z,k0-1)
                if k0>1:aa-=k0*(k0-1)*step*step*power(z,k0-2)*L0
                t=[dx[a]*aa*fv*fw,dx[b]*power(z,k0)*(4*(1-v)-3*L0)*power(fv,5)*fw,dx[c]*power(z,k0)*(4*(1-w)-3*L0)*power(fw,5)*fv]
                loss_d.append(ce(sum(max(A(0),j.upper()) for j in t)*S/8))
            terms.append(loss_d)
        for perm in permutations(range(3)):
            a,b,c=map(ijk.__getitem__,perm)
            err[a,b,c]=[loss]+[U[k0] for k0 in perm]+[L[k0] for k0 in perm]+sum((terms[k0] for k0 in perm),[])
    assert np.max(abs(arr.astype('i8')))<1<<27 and np.max(abs(err.astype('i8')))<1<<28
    return arr,err
def leg(n):
    x=knots(n)
    out=[]
    for l,r in zip(x,x[1:]):
        p=np.polynomial.Polynomial([Q(0),Q(1)])
        c=(r+l)/2
        # cubic Taylor polynomial of 1/2 times f at c, rounded down.
        t=(p-c)/(1-c)
        den=2-2*c
        root=Q(math.isqrt((1<<100)*den.denominator//den.numerator),1<<50)
        pot=(1+t*Q(1,2)+t*t*Q(3,8)+t*t*t*Q(5,16))*(root/2)
        assert (r-c)/(1-c)<Q(1,2)
        a,b=np.polynomial.Polynomial([Q(1)]),p
        seq=[pot,-p]
        for j in range(2,7):
            a,b=b,((2*j-1)*p*b-(j-1)*a)*Q(1,j);seq.append(-b)
        a,b=np.polynomial.Polynomial([Q(1)]),(2*p-A0-B)/(B-A0)
        z=b;seq.append(b)
        for j in range(2,5):
            a,b=b,2*z*b-a;seq.append(b)
        row=[]
        for v in seq:
            assert all(isinstance(t,Q) or isinstance(t,int) for t in v.coef)
            row.append([(q*(1<<26))//1 for q in bernstein(v.coef.tolist(),l,r,D)])
        out.append(np.asarray(row).T.tolist())
    out=np.array(out,dtype=np.int64)
    assert np.max(np.abs(out))<=1<<28
    return out
def bounds():
    return [(A0,B),(-1,Q(".025"))]+[(2*m*A0*A0/(1+(m-1)*B)-1,Q(".355")) for m in range(1,5)] + [(-1,Q(".355")),(Q("-.726"),Q(".447")),(Q("-.726"),Q(".365")),(Q("-.726"),Q(".365"))]
def create(fn,n):
    t0=time.time()
    with open(fn,'wb') as f:
        assert n in (16,32,64,128)
        p,rows=table(6,5,bounds())
        assert rows==448
        np.array([n],dtype='i4').tofile(f)
        np.array(p,dtype='i8').tofile(f)
        for lev in (8,16,32,64,128):
            if lev>n:break
            z=leg(lev);z.tofile(f)
            a,e=trig(lev);a.tofile(f);e.tofile(f)
            print('level',lev,'admissible cubes',(e[:,:,:,0]>=0).sum(),'seconds',round(time.time()-t0,2),flush=True)
if __name__=='__main__':create(sys.argv[1],int(sys.argv[2]))
