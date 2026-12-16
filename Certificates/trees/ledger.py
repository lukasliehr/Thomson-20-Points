"""Exact conservation of the original graph6 keys and checked trees."""
from pathlib import Path
from multiprocessing import get_context
import hashlib,sys,collections
from treecheck import init,one
if not __debug__:raise RuntimeError('Enable assertions')
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'sieve'))
from domains import decode
sys.path.pop(0)
def cases(fn,n=None):
    raw=Path(fn).read_bytes()
    assert len(raw)%34==0
    data=[raw[i:i+33] for i in range(0,len(raw),34)]
    assert len(data)==len(set(data)) and all(len(k)==33 and k[0]==83 for k in data)
    assert b''.join(k+b'\n' for k in data)==raw
    if n:assert len(data)==n
    return data
def task(path):
    k=one(path,rows)
    size=path.stat().st_size
    leaves=(size-34+3)//(3808+1+3)
    assert size==34+3809*leaves+3*(leaves-1)
    return k,leaves
def output(fn,data):
    if '--write' in sys.argv:fn.write_bytes(data)
    assert fn.read_bytes()==data
    print('checked',fn.name,hashlib.sha256(data).hexdigest())
if __name__=='__main__':
    rows=cases(root/'sieve'/'remaining.g6',91536)
    rev={r:k+1 for k,r in enumerate(rows)}
    a=cases(root/'faces'/'V5.g6',19825);b=cases(root/'faces'/'V5open.g6',6598);c=cases(root/'slopes'/'V5open.g6',393)
    for u,v in [(rows,a),(a,b),(b,c)]:
        keep=set(v);assert v==[r for r in u if r in keep]
    init(sys.argv[1])
    paths=sorted(Path(sys.argv[2]).glob("*.bin"))
    assert paths
    with get_context('fork').Pool(int(sys.argv[3])) as pool:
        checks=pool.map(task,paths,chunksize=1)
    closed=dict(checks)
    assert len(closed)==len(checks) and set(closed)<=set(c)
    tail=[r for r in c if r not in closed]
    assert rows[34559] in tail
    print("PASS from 91536, degree filter",len(a),"faces",len(b),"Delaunay",len(c))
    print("PASS",len(closed),"extra exclusions,",sum(v==1 for v in closed.values()),"single leaf,",sum(closed.values()),"total leaves,",len(tail),"unresolved")
    lines=[int(r.split()[0]) for r in (root/'sieve'/'benchmarks.txt').read_text().splitlines()]
    assert len(lines)==15
    benchmark=[i for i in lines if rows[i-1] in tail]
    print('unresolved benchmarks',benchmark)
    print("candidate one-based residual line",tail.index(rows[34559])+1)
    out=root/'day'
    out.mkdir(exist_ok=True)
    output(out/'remaining.g6',b''.join(k+b'\n' for k in tail))
    t='line\tsource_line\tn4\tn7\tgraph6\n'
    hist=collections.Counter()
    for i,k in enumerate(tail,1):
        d=[len(x) for x in decode(k)]
        hist[d.count(4),d.count(7)]+=1
        t+=f'{i}\t{rev[k]}\t{d.count(4)}\t{d.count(7)}\t{k.decode()}\n'
    output(out/'index.tsv',t.encode())
    print('n4 n7 records')
    for key in sorted(hist):print(*key,hist[key])
