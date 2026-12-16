"""One checked Legendre bound per triangulated hull.
The parameters are conditional. See the report for the certified hypotheses."""
import numpy as np
from pathlib import Path
import sys,ctypes as ct, math,time
from fractions import Fraction as F
import table
n=20
I,J=np.triu_indices(20,1)
def matrix(key):
    assert len(key)==33 and key[0]==83 and all(63<=q<=126 for q in key[1:]) and ((key[-1]-63)&3)==0
    G=np.zeros((20,20),dtype=np.int16)
    G[np.tril_indices(20,-1)]=np.unpackbits((np.frombuffer(key[1:],dtype='u1')-63)[:,None],axis=1)[:,2:].reshape(-1)[:190]
    return G+G.T
a,b=F('.425'),F('.778')
l=F('.273608')
# First slot for edges, then c=0. Slots 2-9 depend on the existence of
# a diagonal and the number of common neighbours (c=1,2,3 or >=4).
ds=[(l,b),(-1,F('.19'))]+[(2*m*l*l/(1+(m-1)*b)-1,high)
     for high in [a,F('.455')] for m in range(1,5)]
def indices(G):
    C=G@G; edges=G[I,J]>0
    assert G.sum()==108 and G.sum(axis=1).min()>=4 and G.sum(axis=1).max()<=8 and np.all(C[G==1]==2)
    i,j=I[edges],J[edges]
    x,y=np.nonzero(G[i]*G[j])[1].reshape(-1,2).T
    opposite=np.zeros_like(G)
    opposite[x,y]=opposite[y,x]=1
    assert not np.any(G*opposite)
    return np.ascontiguousarray(np.where(edges,0,1+np.minimum(4,C[I,J])+4*opposite[I,J]),dtype='u1')
class Trial:
 def __init__(self,fast):
    depth=4 if fast else 5
    self.quick=fast
    self.ds=ds
    self.values=np.array(ds,float)
    self.coeff,self.rows=table.table(6,depth,ds)
    self.ranks=bytes([9,3,4,3,2,4])
    lib=ct.CDLL("./fast.so" if fast else "./refine.so")
    self.check=lib.check_bound
    self.check.restype=ct.c_int64
    self.check.argtypes=[ct.c_int,ct.c_int,ct.c_int,ct.POINTER(ct.c_int64),ct.c_char_p,ct.c_char_p,ct.c_char_p,ct.c_char_p]
