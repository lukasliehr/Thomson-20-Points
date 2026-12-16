"""Exact replay including matching the candidate hull and verifying interval coverage."""
from compact import unpack,check16
from hull import *
from math import isqrt
if not __debug__: raise RuntimeError("Enable assertions for the certifier")
check16.use_gmpy2()
U=Q(150881568334,10**9)
local=Q(21,100)

def verify(file,width,limit=local,event=None):
 assert type(width)==int and width!=0
 ct=unpack(file)
 assert ct.event==event
 if event:print("Condition on a member below or at the stated threshold",event)
 assert ct.sizes==[1]*20 and sorted(ct.edges)==pairs and len(ct.triples)==1140
 c,ts=check16.penalty_form(ct)
 c=check16.as_fraction(c)
 assert c>0
 ref=[list(map(int,r.split())) for r in (case/'reference.txt').read_text().splitlines()]
 assert len(ref)==20 and all(len(p)==3 and any(p) for p in ref)
 error=Q(0)
 if width<0:
  from domains import conditional
  intervals=conditional({-1:"stable",-2:"poles",-3:"firm",-4:"band",-5:"thin",-6:"bridge",-7:"marked25",-8:"marked21"}[width])
 else:intervals=hullbox(width)
 assert len(he)==54 and sum(support(t) for t in itertools.combinations(range(20),3))==36
 for (i,j),a,(lo,hi) in zip(pairs,centers,intervals,strict=True):
  x,y=ref[i],ref[j]
  m=sum(v*w for v,w in zip(x,y))
  b=isqrt(sum(v*v for v in x)*sum(w*w for w in y))
  assert b>0
  l,r=sorted([Q(m,b),Q(m,b+1)])
  assert a-Q(1,10**11)<=l<=r<=a+Q(1,10**11)
  assert (r<Q(4,10)) or (l>Q(4,10))
  e=i,j
  t=check16.as_fraction(ts[e])
  error+=max(abs(t-l),abs(t-r))**2
  row=ct.pair[e]
  assert check16.as_fraction(row['lo'])<=lo<=a<=hi<=check16.as_fraction(row['hi'])
 assert error<Q(1,10**18)
 dd=check16.verify(ct)
 B=check16.as_fraction(dd['bound'])
 print("Hull width (milli)",width,'coefficient',c)
 print('Lower bound',check16.dec_floor(B,18),'loss',check16.dec_ceil(U-B,18))
 if event is not None:
  assert B>U
  print("PASS. The marked-member hypothesis requires E>U.")
  return c,B,None
 assert B<=U
 q=(U-B)*10**12/c
 radius=Q(isqrt(q.numerator//q.denominator)+2,10**6)
 print('Gram radius below',float(radius))
 assert 0<radius<=limit and B>U-c*(radius-Q(1,10**9))**2
 print('PASS. The stated hull box and E <= 150.881568334 imply this reference Gram ball.')
 return c,B,radius

if __name__=="__main__":
 mark=(int(sys.argv[3]),Q(sys.argv[4])) if len(sys.argv)==5 else None
 verify(Path(sys.argv[1]),int(sys.argv[2]),event=mark)
