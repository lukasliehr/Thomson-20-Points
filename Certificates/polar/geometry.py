"""Small rational inequalities for marked spherical caps and hull diagonals."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
if not __debug__: raise RuntimeError("Enable assertions")

b=Q('.778')
a=Q('.425')
lo=Q('.273608')
h=Q('.798')
B=Q('.765')
fifth=Q('.79')
if not 2*B-b > Q('.74'): raise ValueError('two-spoke applicability')
assert Q('2.247')-2*b>Q('.69')

def crossing(t):
    p=(1+t)/2
    assert b*b < p < B
    assert b-2*p+b*p<0
    D=(b-p)/(1-b)
    d=(b-p)/(1-p)
    assert d<=D<1
    effective=B+(b-B)*D
    assert effective-2*p+effective*p<0
    eta=(effective-p)/(1-effective)
    return 2*(p-eta**2)/(1-eta**2)-1,effective

assert crossing(Q('.447'))[0] > a
diag,eff=crossing(a)
assert diag>Q('.388') and eff<Q('.769')
p=(1+a)/2
d=(Q('.769')-p)/(1-p)
assert (1-2*d-d*d)*(1-p)>2*d*(b-p)
assert b-2*(b-p+(1-p)*d)/(1-d)>Q('.474')
print("PASS hull cap 0.447, flip sides >0.474, flipped hull product >0.388")

# Two consecutive crossings create five points in a cap. Use a single
# outward bound for the normal coefficient over this full interval.
p0=(1+Q('.355'))/2
p1=(1+Q('.447'))/2
g2=1-B**2/p0-(b-B)**2/(1-p1)
assert p0>b*p1 and g2>0
K2=(B-p0)**2/g2
assert p0**2>fifth**2*(p0+K2)
print("PASS unique crossing threshold 0.355")

# Root-direction cap and hinge checks. All transcendental functions
# disappear by the addition laws for cosines. Square roots are rounded.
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

def nocommon(l,r,depth=0):
    u,v,x=l;U,V,X=r
    c1=cosine_upper(u,U,x,X,b)
    c2=cosine_upper(v,V,x,X,Q('.447'))
    z=sum_cos(c1,c2)
    if U*V+mul_root(z,u,v,U,V)<Q('.025'):return 1
    return subdivide(nocommon,l,r,depth)

def subdivide(fun,l,r,depth):
    assert depth<55
    k=max(range(len(l)),key=lambda i:r[i]-l[i])
    m=(l[k]+r[k])/2
    return fun(l,r[:k]+(m,)+r[k+1:],depth+1)+fun(l[:k]+(m,)+l[k+1:],r,depth+1)

if __name__=='__main__':
    print("PASS at least three common hull neighbors give product <0.365, boxes",triangle((lo,lo),(b,b)))
    print("PASS no common hull neighbor gives product <0.025, boxes",nocommon((a,a,Q('.474')),(Q('.447'),b,b)))
    assert 2*((a+lo)/2)**2/((1+b)/2)-1>Q('-.726')
    print("PASS opposite diagonal floor -0.726")

# Iterate the cap by one unit of graph distance. At a root with no
# close neighbors of the target, two consecutive angular directions
# cannot leave a large enough gap to contain the target direction.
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

if __name__=='__main__':
    m=Q('.025')
    for d,T in [(4,Q('-.347')),(5,Q('-.730'))]:
        distance_step(T,m)
        print("PASS distance >=",d,"forces product below",T)
        m=T
