"""Exact interval propagation for the four pilot trees."""
from pilot import *
K=32
S=10**9
U=F('150.881568334')
grid=np.array([[K*table.chord(r)+(table.chord(l)+1-table.chord(r))*i for i in range(K+1)] for l,r in ds],dtype=np.int64)
Z=1-.5*(grid/(S*K))**2
def lower_cut(r,q):
    # first segment boundary with product <= q
    return next((k for k,t in enumerate(r) if int(t)**2*q.denominator>=2*(q.denominator-q.numerator)*(K*S)**2),K)
cut=np.array([[lower_cut(r,q) for q in (a,F('.37'),F('.465'))] for r in grid])
start=np.cumsum([0,9,3,4,3,2])
def data(key):
    G=matrix(key)
    ids=indices(G)
    pos=np.zeros((20,20),dtype=int);pos[I,J]=pos[J,I]=np.arange(190)
    E=np.where(G[I,J]==1)[0]; i,j=I[E],J[E]
    x,y=np.nonzero(G[i]*G[j])[1].reshape(-1,2).T
    # Other sides at each diagonal.
    sides=np.array([pos[i,x],pos[i,y],pos[j,x],pos[j,y]]).T
    opp=pos[x,y]
    # Store every edge that has a given opposite pair. A flip can only require
    # *one* of these to be absent.
    single=np.bincount(opp,minlength=190)[opp]==1
    return ids,E,opp,sides,single
def tighten(cuts,D):
    ids,E,opp,adj,single=D
    # Narrow to supersets using integer rounding. Equality is never removed.
    lo,hi=cuts.T
    force=lo[E]>=cut[ids[E],0]
    if np.any(force):
        h=adj[force].ravel()
        hi[h]=np.minimum(hi[h],cut[ids[h],0])
    positive=hi[opp]<cut[ids[opp],0]
    if np.any(positive&single):
        v=positive&single
        h=adj[v].ravel()
        hi[h]=np.minimum(hi[h],cut[ids[h],0])
        x=E[v]
        lo[x]=np.maximum(lo[x],cut[ids[x],0]-1)
        hi[x]=np.minimum(hi[x],cut[ids[x],1])
    forbid=(hi[E]<cut[ids[E],0]) | (lo[E]>=cut[ids[E],1])
    h=opp[forbid&single]
    lo[h]=np.maximum(lo[h],cut[ids[h],0]-1)
    return bool(np.all(lo<hi))
