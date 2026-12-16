"""Conditional hull intervals. Uses only pair inequalities, the crossing result and W25,W21."""
import sys
sys.path.insert(0,'../hullbridge')
from hull import *
def stage(mode):
    # Nonnegative numbers condition on all 51 nominal products. Negative modes condition on earlier marks.
    floor={25:535,21:504}
    if mode==-1:pass
    elif mode==-2:floor.update({24:460})
    elif mode==-3:floor.update({24:460,23:455})
    elif mode==-4:floor.update({24:460,23:455,22:430})
    elif mode==-5:floor.update({24:502,23:497})
    elif mode==-6:floor.update({24:502,23:497,22:455})
    elif mode==-7:floor.update({24:502,23:497,22:475,20:450})
    elif mode==-8:floor.update({24:502,23:497,22:450,20:425})
    elif mode==-9:floor.update({24:502})
    elif mode==-10:floor.update({24:502,23:497,22:485})
    elif mode==-11:floor.update({24:502,23:520,22:452})
    elif mode==-12:floor.update({24:502,23:520,22:452,20:375})
    elif mode==-13:floor.update({24:502,23:520,22:480,20:395})
    elif mode==-14:floor.update({24:502,23:520,22:480,20:425})
    elif mode==-15:floor.update({24:502,23:520,22:452,20:425})
    elif mode==-16:floor.update({24:580,23:560,25:585,22:452})
    elif mode==-17:floor.update({24:580,23:560,25:585,22:500})
    elif mode==-18:floor.update({24:580,23:560,25:585,22:500,20:425})
    elif mode==-19:floor.update({24:580,23:560,25:585,22:500,20:450})
    elif mode==-20:floor.update({24:580,23:567,25:613,22:452})
    elif mode==-21:floor.update({24:580,23:567,25:613,22:525})
    elif mode==-22:floor.update({24:580,23:567,25:613,22:525,20:425})
    elif mode==-23:floor.update({24:580,23:567,25:613,22:525,20:390})
    elif mode==-24:floor.update({24:580,23:567,25:613,22:525,21:545})
    elif mode==-25:floor.update({24:580,23:567,25:613,22:525,20:450})
    elif mode==-26:floor.update({24:580,23:567,25:613,22:525,21:545,20:425})
    elif mode==-27:floor.update({24:580,23:567,25:613,22:525,21:545,20:430})
    elif mode==-28:floor.update({24:580,23:567,25:613,22:525,21:567,20:442})
    elif mode==-29:floor.update({24:580,23:567,25:613,22:525,21:567,20:450})
    else:
        assert 0<mode<=500
        floor.update({k:mode for k in (24,23,22,20)})
    z={e:l for e in he}
    for k,v in floor.items():
        for e in orbits[k]["entries"]:
            z[tuple(e)]=Q(v,1000)
    must={e for e in he if z[e]>=a}
    may=he|{tuple(sorted(link(i)&link(j))) for i,j in he-must}
    def edge(i,j):return tuple(sorted((i,j)))
    D=[[0 if i==j else 1 if edge(i,j) in he else 50 for j in range(20)] for i in range(20)]
    for k in range(20):
        for i in range(20):
            for j in range(20):D[i][j]=min(D[i][j],D[i][k]+D[k][j])
    out=[]
    for e,(lo,hi) in zip(pairs,hullbox(),strict=True):
        i,j=e
        if e in he:lo=max(lo,z[e])
        else:
            c=link(i)&link(j)
            opp=any(edge(u,v) in he for u,v in itertools.combinations(c,2))
            if opp:lo=max(lo,Q('-.726'))
            hi=min(hi,Q('.355') if not opp else Q('.365') if len(c)>=3 else Q('.447'))
            if e not in may:hi=min(hi,a)
            if D[i][j]>=3:hi=min(hi,Q('.025'))
            if D[i][j]>=4:hi=min(hi,Q('-.347'))
            if D[i][j]>=5:hi=min(hi,Q('-.730'))
            if not any(edge(k,i) in may and edge(k,j) in may for k in range(20)):hi=min(hi,Q('.025'))
            q=sorted([z[edge(i,k)]+z[edge(j,k)] for k in c],reverse=True)
            for m in range(1,len(q)+1):lo=max(lo,sum(q[:m])**2/(2*m*(1+(m-1)*b))-1)
        assert lo<=cent[e]<=hi and lo<hi
        out.append((lo,hi))
    return out
