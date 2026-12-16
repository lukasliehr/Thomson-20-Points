"""Small rational inequalities for marked spherical caps and hull diagonals."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
if not __debug__: raise RuntimeError("Enable assertions")

b=Q('.778')
a=Q('.425')
lo=Q('.29605')
h=Q('.805')
B=Q('.765')
fifth=Q('.79')
if not 2*B-b > Q('.74'): raise ValueError('two-spoke applicability')
assert Q('2.247')-2*b>Q('.69')

den=10**10
@lru_cache(None)
def root(x):
    assert x>=0
    return Q(isqrt((x.numerator*den**2)//x.denominator),den)
def rootup(x):return root(x)+Q(1,den)

# Upper bound on the cosine of a sum of two angles whose individual
# cosines are bounded above by u,v. The sum of the actual angles is <=pi.
def sum_cos(u,v):
    if max(u,v)>=1:return Q(1)
    if min(u,v)<=-1:return Q(-1)
    if u+v<=0:return Q(-1)
    return u*v-root((1-u*u)*(1-v*v))

@lru_cache(None)
def c(p):
    if p<=h*h:
        return root((h*h-p*p)/(1-p*p))
    return root(h*h*(1-p)/((1-h*h)*(1+p)))

def alpha_sum_cos(p,q,r):
    # cos(alpha(p)+alpha(q)+2*alpha(r)) for an upper angle sum,
    # rounded up. On [pi,2pi] the cosine increases. An upper
    # angle sum below pi is already impossible.
    u,v,w=c(p),c(q),c(r)
    x,y=1-u*u,1-v*v
    first=u*v-rootup(x*y),u*v-root(x*y)
    z=2*w*w-1
    sin1=u*root(y)+v*root(x)
    sin2=2*w*root(1-w*w)
    return max(first[0]*z,first[1]*z)-sin1*sin2

def mul_root(t,p,q,P,Q1):
    if t<0:return t*root((1-P*P)*(1-Q1*Q1))
    return t*rootup((1-p*p)*(1-q*q))

def triangle(l,r,depth=0):
    p,q=l;P,Q1=r
    if p+q>2*B:return 1
    m=min(b,2*B-p,2*B-q,Q('2.247')-p-q)
    assert m>lo
    z=alpha_sum_cos(P,Q1,m)
    if P*Q1+mul_root(z,p,q,P,Q1)<Q('.365'):return 1
    return subdivide(triangle,l,r,depth)

def cosine_upper(p,u,x,z,t):
    # p<=v<=u, x<=w<=z. For fixed w the derivative has the sign
    # of t*v-w, hence the maximum is at a corner in both variables.
    vals=[]
    for i in [p,u]:
        for j in [x,z]:
            q=t-i*j
            den=(1-i*i)*(1-j*j)
            vals.append(q/(root(den) if q>=0 else rootup(den)))
    return max(vals)

def subdivide(fun,l,r,depth):
    assert depth<55
    k=max(range(len(l)),key=lambda i:r[i]-l[i])
    m=(l[k]+r[k])/2
    return fun(l,r[:k]+(m,)+r[k+1:],depth+1)+fun(l[:k]+(m,)+l[k+1:],r,depth+1)

def distance_step(T,m,count=130):
    assert -1<T<m and m*T<2*B-b
    if m>=0: assert T<0
    # The upper support cosine is computed on an enlarged spoke pair
    # x+y=2B, with B<=x<=b, swapping vertices if necessary.
    def a(z):
        d=(m-T*z)
        den=(1-z*z)*(1-T*T)
        return d/(root(den) if d>=0 else rootup(den))
    for k in range(count):
        x=B+(b-B)*Q(k+1,count)
        y=B-(b-B)*Q(k,count)
        x1,y1=a(x),a(y)
        assert abs(x1)<1 and abs(y1)<1
        u,v=c(x),c(y)
        assert u>0 and v>0
        # The lower bound on the gap is strictly greater than
        # the upper bound obtained using the two support angles.
        assert sum_cos(x1,y1)<u*v-rootup((1-u*u)*(1-v*v))


def side_bounds(t,steps=2500):
    p=(1+t)/2
    P=(1+a)/2
    assert a<=t<=Q('.447') and (b-p)/(1-p)<Q(1,4)
    assert b-2*p+b*p<0 and b*b<p and p<B
    result=Q(2);mn=Q(2)
    for i in range(steps):
        l=Q(i,4*steps)
        u=Q(i+1,4*steps)
        e=B+(b-B)*u
        r=p+(1-p)*l*l
        c=(e-r)/(1-e)
        if c<0 or p+(1-p)*l>B+(b-B)*c or r>P+(1-P)*c*c:
            continue
        assert c<1
        rho=(1-c)/2
        w=max(b-(b-p+(1-p)*u)/rho,2*B-b-2*(B-p)/rho)
        result=min(result,w);mn=min(mn,2*(r-c*c)/(1-c*c)-1)
    return result,mn

def side_lower(t):return side_bounds(t)[0]

def common(Qcap,target,l,r,depth=0):
    u,v,x=l;U,V,X=r
    c1=cosine_upper(u,U,x,X,b)
    c2=cosine_upper(v,V,x,X,Qcap)
    z=sum_cos(c1,c2)
    if U*V+mul_root(z,u,v,U,V)<target:return 1
    assert depth<55
    k=max(range(len(l)),key=lambda i:r[i]-l[i])
    m=(l[k]+r[k])/2
    return common(Qcap,target,l,r[:k]+(m,)+r[k+1:],depth+1)+common(Qcap,target,l[:k]+(m,)+l[k+1:],r,depth+1)

def check_limit(level,target,width):
    u=level; top=Q('.445')
    x=side_lower(level)
    count=common(top,target,(level,level,x),(top,top,b))
    while u<top:
        v=min(top,u+width)
        x=side_lower(u)
        if x<=b: count+=common(v,target,(level,top,x),(v,b,b))
        u=v
    print("Z <=",target,"from level",level,"boxes",count)

# Product threshold on the missing contact, side floor and diagonal floor,
# all in units of 10^-4.
TABLE=[
    (4250,4901,3946),
    (4300,5052,4028),
    (4350,5339,4108),
    (4400,5696,4186),
    (4420,5888,4216),
    (4430,6014,4231),
    (4440,6214,4246),
]
if __name__=='__main__':
    assert lo==2*h*h-1
    assert side_lower(Q('.445'))>b
    print("PASS triangulated hull nonedges have product below .445")
    for t,x,y in TABLE:
        p,q=side_bounds(Q(t,10000))
        assert p>Q(x,10000) and q>Q(y,10000)
        print("PASS missing product >=",Q(t,10000),"implies sides >",Q(x,10000),"and crossed edge >",Q(y,10000))
    check_limit(Q('.435'),Q('-.04'),Q('.0002'))
    for t,m in [('-0.428','-0.04'),('-0.805','-0.428')]:
        distance_step(Q(t),Q(m))
        print("PASS distance cut",m,"to",t)
    assert 2*lo*lo-1>Q('-.825')
    assert 2*((a+lo)/2)**2/((1+b)/2)-1>Q('-.708')
    assert 2*Q('.851')**2-1>Q('.445')
    print("PASS common and opposite floors and far-pair clique implication")
