"""Enumerate all adjacency identifications by propagation across triangular faces."""
from pathlib import Path
import itertools,sys
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'sieve'))
from domains import decode,pairs,extract
sys.path.pop(0)
def image(G,M):
    p=[0]*20
    for i,v in enumerate(G):
        for j in v:p[M[i]]|=1<<M[j]
    return p
def matches(G,H):
    target=[sum(1<<j for j in s) for s in H]
    if sorted(map(len,G))!=sorted(map(len,H)):return
    i,j=next(e for e in pairs if e[1] in G[e[0]]);k=min(G[i]&G[j])
    for u in range(20):
        if len(G[i])!=len(H[u]):continue
        for v in H[u]:
            if len(G[j])!=len(H[v]):continue
            for w in H[u]&H[v]:
                if len(G[k])!=len(H[w]):continue
                m={i:u,j:v,k:w}
                todo=[(i,j,k),(j,k,i),(k,i,j)]
                while todo:
                    a,b,c=todo.pop()
                    p,=G[a]&G[b]-{c}
                    if p in m:continue
                    if m[b] not in H[m[a]] or m[c] not in H[m[a]]&H[m[b]]:break
                    q,=H[m[a]]&H[m[b]]-{m[c]}
                    if len(G[p])!=len(H[q]) or q in m.values():break
                    m[p]=q
                    todo.extend(((a,p,b),(b,p,a)))
                if len(m)==20 and image(G,m)==target:yield [m[k] for k in range(20)]
