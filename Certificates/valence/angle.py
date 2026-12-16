"""Upper cosine tensor with a certified concave angular minorant."""
import math,subprocess
from check import Q,X,Y,Z,tensor
def table():
    # For 0<=z<=1.5707 the degree-18 Taylor partial sum is a lower bound for cos(z).
    den=math.factorial(18)*10**72
    a=[(-1)**k*(den//(math.factorial(2*k)*10**(8*k))) for k in range(10)]
    for i in range(15708):
        q=0
        for c in reversed(a):q=q*i*i+c
        yield -((q<<40)//den)
def majorant():
    a,b=Q(2736,10000),Q(778,1000)
    u,v,w=a+(b-a)*X,a+(b-a)*Y,-1+(1+b)*Z
    rho=Q(403,1000)
    assert (Q(17,50)-a*a)*50/33<rho and (b*b-Q(17,50))*50/33<rho
    r=Q(math.isqrt(50*10**30//33),10**15)
    assert r*r<=Q(50,33)<(r+Q(1,10**15))**2
    tail=Q(1,10**15)/(1-rho)+(r+Q(1,10**15))*Q(math.comb(24,12),4**12)*rho**12/(1-rho)
    def L(t):
        y=(50*t*t-17)/33
        return r*sum(Q(math.comb(2*k,k),4**k)*y**k for k in range(12))
    assert 4*(1-b*b)>1
    return (w-u*v)*L(u)*L(v)+2*(4+tail)*tail
def run(exe,p,d,mu):
    arr=[]
    e=46
    for j,f in enumerate((p,d,majorant())):
        raw,q=tensor(f)
        if j==0:
            while max(map(abs,raw))*(1<<e)>(1<<59)*q:e-=1
            assert e>26
            arr.extend([(x<<e)//q for x in raw])
        else:arr.extend([-((-x<<(46 if j==1 else 40))//q) for x in raw])
    assert mu>=0
    data=[(int(mu.numerator)<<e)//int(mu.denominator),*table(),*arr]
    proc=subprocess.run([exe],input=' '.join(map(str,data)),stdout=subprocess.PIPE,text=True,check=True)
    loss,nodes=map(int,proc.stdout.split())
    assert loss>=0 and nodes>0
    return Q(loss,1<<e),nodes
