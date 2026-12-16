"""Emit an exact problem instance from the remaining hull queue. Lines are one-based."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as Q
import argparse, json,sys
if not __debug__:raise RuntimeError('Assertions required')
n=20
pairs=list(combinations(range(n),2))
index={e:i for i,e in enumerate(pairs)}
a,b,l=map(Q,['.425','.778','.273608'])
def decode(row):
    assert len(row)==33 and row[0]==83 and all(63<=t<=126 for t in row[1:])
    assert (row[32]-63)%4==0
    nb=[set() for _ in range(n)]
    for j in range(n):
        for i in range(j):
            k=j*(j-1)//2+i
            if ((row[1+k//6]-63)>>(5-k%6))&1:nb[i].add(j);nb[j].add(i)
    assert all(4<=len(u)<=7 for u in nb) and sum(map(len,nb))==108
    return nb
def pair(i,j):return index[tuple(sorted((i,j)))]
def extract(row):
    nb=decode(row)
    triangles=set()
    cross=[[] for _ in pairs]
    edges={}
    for k,(i,j) in enumerate(pairs):
        if j not in nb[i]:continue
        x,y=sorted(nb[i]&nb[j])
        assert y not in nb[x]
        diag=pair(x,y)
        cross[diag].append(k)
        sides=[pair(i,x),pair(i,y),pair(j,x),pair(j,y)]
        edges[k]=dict(opposite=diag,sides=sides)
        for z in [x,y]:triangles.add(tuple(sorted((i,j,z))))
    assert len(triangles)==36
    intervals=[]
    for k,(i,j) in enumerate(pairs):
        c=len(nb[i]&nb[j])
        if k in edges: low,high=l,b
        elif not c:low,high=Q(-1),Q('.19')
        else:
            low=2*c*l*l/(1+(c-1)*b)-1
            high=Q('.455') if cross[k] else a
        intervals.append([str(low),str(high)])
    return dict(graph6=row.decode(),degrees=list(map(len,nb)),pairs=pairs,
                product_intervals=intervals,face_edges=[[pair(i,j),pair(i,k),pair(j,k)] for i,j,k in sorted(triangles)],
                hull_edges=edges,insertion_sources={k:v for k,v in enumerate(cross) if v})
def specialize(instance,deletions,flips):
    # Return necessary intervals or raise an assertion for a failed graph condition.
    # This function tests completed assignments only.
    rem=set(deletions); rev=set(flips); E=instance["hull_edges"]
    W=rem|rev
    assert not rem&rev and W<=E.keys() and len(rem)<=7
    assert all(len(W.intersection(f))<=1 for f in instance["face_edges"])
    add={E[k]["opposite"] for k in rev}
    assert len(add)==len(rev) and not add&E.keys()
    G=(E.keys()-W)|add
    nb=[set() for _ in range(n)]
    for k in G:
        i,j=pairs[k];nb[i].add(j);nb[j].add(i)
    d=list(map(len,nb));V=d.count(4)+d.count(7)
    assert min(d)>=4 and max(d)<=7 and V<=8 and 5*V+4*len(G)<=248
    cc=[len(nb[i]&nb[j]) for i,j in pairs]
    assert sum(cc[k] for k in G)==3*(2*len(G)-72)
    assert all(cc[k]<=2 for k in G)
    for i in range(n):
        assert sum(cc[pair(i,j)] for j in nb[i])>=2*(0,1,3,5)[d[i]-4]
    high_sides={r for k in rev for r in E[k]['sides']}
    out=[]
    for k,raw in enumerate(instance['product_intervals']):
        lo,hi=map(Q,raw)
        if k in G:lo=max(lo,a)
        else:hi=min(hi,a)
        if k in high_sides:lo=max(lo,Q('.438'))
        if k in rev:lo=max(lo,Q('.37'))
        c=cc[k]
        if c:lo=max(lo,2*c*a*a/(1+(c-1)*b)-1)
        elif k in G:lo=max(lo,Q('.56'))
        else:hi=min(hi,Q('.025'))
        assert lo<=hi
        out.append([str(lo),str(hi)])
    return dict(contacts=sorted(G),degrees=d,product_intervals=out)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("line",type=int)
    parser.add_argument("--delete",nargs="*",type=int)
    parser.add_argument("--flip",nargs="*",type=int)
    args=parser.parse_args()
    with Path(__file__).with_name("remaining.g6").open("rb") as f:
        assert 1<=args.line<=91536
        f.seek(34*(args.line-1));row=f.read(34)
    assert row[-1]==10
    inst=extract(row[:-1])
    if args.delete is not None or args.flip is not None:
        inst["restriction"]=specialize(inst,args.delete or [],args.flip or [])
    print(json.dumps(inst,separators=(',',':')))
if __name__=="__main__":main()
