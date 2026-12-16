"""Audit proof interfaces with standard Python and no imports from the CAP.

Usage: python3 -B Verification/audit.py Certificates
The main proof verifies polynomial signs and strict energy inequalities. This
additional check assumes those cut and leaf comparisons and checks coverage.
"""
import json, lzma, math, struct, sys
from itertools import combinations
from fractions import Fraction as F
from pathlib import Path
if not __debug__:
    raise RuntimeError("Enable assertions")
root = Path(sys.argv[1])
V = range(20)
pairs = list(combinations(V, 2))

def rows(name, n):
    raw = (root/name).read_bytes()
    keys = raw.splitlines()
    assert len(set(keys)) == len(keys) == n
    assert raw == b"".join(k+b"\n" for k in keys)
    assert all(len(k)==33 and k[0]==83 and min(k)>=63 and max(k)<=126 and
               (k[-1]-63)%4==0 for k in keys)
    return keys

def to_key(m):
    # Re-encode adjacency masks using one 192-bit integer.
    deg = [x.bit_count() for x in m]
    assert sum(deg)==108 and min(deg)>=4 and max(deg)<=7
    assert deg.count(4)+deg.count(7)<=5
    x = 0
    for j in V:
        assert m[j] < (1<<20) and not (m[j]>>j)&1
        for i in range(j):
            b = (m[j]>>i)&1
            assert b == (m[i]>>j)&1
            x = 2*x+b
    x *= 4
    return b"S"+bytes(63+((x>>q)&63) for q in range(186,-1,-6))

def graph(k):
    s = ''.join(format(z-63,'06b') for z in k[1:])
    E = {(i,j) for i,j in pairs if s[j*(j-1)//2+i]=='1'}
    assert len(E)==54
    return E

with lzma.open(root/'leaner/accepted.bin.xz','rb') as f:
    masks = f.read()
A = {to_key(m) for m in struct.iter_unpack('<20I',masks)}
assert len(A)==len(masks)//80==33493
q = rows('sieve/queue7.g6',91553)
r = rows('sieve/remaining.g6',91536)
pilot = {f.read_bytes()[:33] for f in (root/'sieve/trees').glob('*.bin')}
assert len(pilot)==17 and set(q)-set(r)==pilot and set(r)<=set(q)
x = rows('faces/V5.g6',19825)
y = rows('faces/V5open.g6',6598)
z = rows('slopes/V5open.g6',393)
assert len(A & set(q))==19829 and len(A & pilot)==4
assert [k for k in r if k in A]==x
set_y, set_z = set(y), set(z)
assert [k for k in x if k in set_y]==y
assert [k for k in y if k in set_z]==z
print("PASS census intersection and complements",len(A),len(A & set(q)),len(x),len(y),len(z))
ids = [34560,34744,47496,48704,48705,48736]
last = rows('day/remaining.g6',6)
assert last==[r[j-1] for j in ids] and rows('day/open.g6',5)==last[1:]
def partition(data, initial, rank=False, allow_open=False):
    pos = 0
    n = 0
    pending = []
    for initial_box in initial:
        stack = [initial_box]
        volume = 0
        while stack:
            box = stack.pop()
            tag = data[pos:pos+1]
            pos += 1
            if tag==b'B':
                e,c = data[pos:pos+2]
                pos += 2
                a,b = box[e]
                assert a<c<b
                lower = box[:e]+[(a,c)]+box[e+1:]
                upper = box[:e]+[(c,b)]+box[e+1:]
                stack.extend([upper,lower] if rank else [lower,upper])
            else:
                assert tag==b'L' or (rank and tag==b'H') or (allow_open and tag==b'O')
                if tag==b'O':
                    pending.append(box)
                else:
                    n += 1
                pos += 3808
                volume += math.prod(b-a for a,b in box)
        assert volume==math.prod(b-a for a,b in initial_box)
    assert pos==len(data)
    return n,pending
done = set()
total = 0
for f in (root/'trees/certified').glob('*.bin'):
    data = f.read_bytes()
    k = r[int(f.stem)-1]
    assert data[:34]==k+b'\n' and k in z and k not in done
    done.add(k)
    total += partition(data[34:], [[(0,64)]*54])[0]
assert len(done)==387 and total==4270 and set(z)==done|set(last)
print("PASS 387 trees, 4270 terminal boxes, six rows",*ids)

def pair(i,j):
    return min(i,j),max(i,j)
def apply(g,p):
    return pair(g[p[0]],g[p[1]])

def automorphisms(E):
    # Backtracking via induced subgraphs, without using the facial rotation system.
    G = [{j for j in V if pair(i,j) in E} for i in V]
    sig = [sorted(len(G[w]) for w in G[i]) for i in V]
    def walk(m):
        if len(m)==20:
            yield tuple(m[i] for i in V)
            return
        i = max(set(V)-m.keys(),key=lambda i:len(G[i]&m.keys()))
        for j in set(V)-set(m.values()):
            if sig[i]==sig[j] and all((v in G[i])==(w in G[j]) for v,w in m.items()):
                yield from walk({**m,i:j})
    return list(walk({}))

def restrict(file, k, E, group, state=None):
    raw = file.read_bytes()
    assert raw[:34]==k+b'\n'
    first = state is None
    if first:
        state = {e:(0,64) for e in E}
    else:
        state.update({p:(-4096,1823) for p in set(pairs)-E})
    seq = sorted(E) if first else pairs
    fmt = '<BBB3808x' if first else '<BBh3808x'
    for i,side,c in struct.iter_unpack(fmt,raw[34:]):
        p = seq[i]
        a,b = state[p]
        assert a<c<b and side in (0,1)
        orbit = {apply(g,p) for g in group if all(state[apply(g,e)]==state[e] for e in state)}
        assert p in orbit
        for e in orbit:
            state[e] = (a,c) if side==0 else (c,b)
    return state

certs = root/'rankend/certs'
for j in [48704,48705]:
    key = r[j-1]
    E = graph(key)
    group = automorphisms(E)
    cuts = restrict(certs/f'second{j-48700}.bin',key,E,group)
    C = [cuts[e] for e in sorted(E)]
    if j==48705:
        assert partition((certs/'base5.tree').read_bytes(),[C],True)==(155,[])
        print("PASS 48705 covers the entire cut domain with 155 leaves")
        continue
    main,pending = partition((certs/'main4.part').read_bytes(),[C],True,True)
    g, = [g for g in group if g!=tuple(V)]
    I = [sorted(E).index(apply(g,e)) for e in sorted(E)]
    assert [I[i] for i in I]==list(range(54)) and C==[C[i] for i in I]
    intersections = {}
    for a,X in enumerate(pending):
        for b,Y in enumerate(pending):
            Z = [(max(X[i][0],Y[h][0]),min(X[i][1],Y[h][1])) for i,h in enumerate(I)]
            if all(l<u for l,u in Z):
                intersections[a,b] = Z
    assert all(intersections[b,a]==[X[i] for i in I] for (a,b),X in intersections.items())
    todo = [Z for (a,b),Z in sorted(intersections.items()) if a<=b]
    extra,_ = partition((certs/'extra4.tree').read_bytes(),todo,True)
    assert (len(pending),len(todo),main+extra)==(96,68,896)
    print("PASS 48704 covers",len(intersections),"ordered intersections through 68 representatives, 896 total leaves")

# Compare the integer reference, the nominal map and the original graph6 row.
X = [tuple(map(int,line.split())) for line in (root/'local/reference.txt').read_text().splitlines()]
assert len(X)==20 and all(len(x)==3 for x in X)
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def exceeds(i,j,u):
    t = dot(X[i],X[j])
    return t>0 and t*t>u*u*dot(X[i],X[i])*dot(X[j],X[j])
ref = {p for p in pairs if exceeds(*p,F(2,5))}
labels = [0,17,13,18,12,2,3,11,9,4,19,15,10,1,8,5,16,14,7,6]
assert sorted(labels)==list(V) and {apply(labels,p) for p in ref}==graph(last[0])
assert sum(exceeds(*p,F(17,40)) for p in pairs)==51
print("PASS 34560 matches all 54 reference edges and the reference has 51 contacts")

def breakpoint(k):
    levels = list(map(F,['.273608','.425','.560','.675','.778']))
    if k==64:
        return levels[4]
    i,h = divmod(k,16)
    return ((16-h)*levels[i]+h*levels[i+1])/16

def implied(E, cuts, sharp):
    # Use a direct enumeration of all common-neighbour subsets and all
    # crossing diagonals. Use integer square root with 21 decimal places.
    h = F('.805' if sharp else '.798')
    b,c = F('.778'), F('.425')
    floor = 2*h*h-1
    G = [{j for j in V if pair(i,j) in E} for i in V]
    out = {p:(max(floor,breakpoint(a)),breakpoint(d)) for p,(a,d) in cuts.items() if p in E}
    def low(i,j):return out[pair(i,j)][0]
    def high(i,j):return out[pair(i,j)][1]
    for i,j in set(pairs)-E:
        a,t = cuts.get((i,j),(-4096,4096))
        lo,hi = F(a,4096),min(F(t,4096),F('.445' if sharp else '.447'))
        common = G[i]&G[j]
        if len(common)>=3:
            hi = min(hi,F('.365'))
        if not common:
            reached = {i}
            for d in range(1,6):
                reached = reached.union(*(G[v] for v in reached))
                if j in reached:
                    break
            assert d>=3
            hi = min(hi,F((['-.040','-.428','-.805'] if sharp else ['.025','-.347','-.730'])[d-3]))
        for m in range(1,len(common)+1):
            for subset in combinations(common,m):
                S = sum(low(i,v)+low(j,v) for v in subset)
                lo = max(lo,S*S/(2*m+2*m*(m-1)*b)-1)
        diagonals = [e for e in E if set(e)<=common]
        if not diagonals:
            hi = min(hi,F('.355'))
        possible = False
        for u,v in diagonals:
            cap = high(u,v)
            sides = [(w,x) for w in (i,j) for x in (u,v)]
            if low(u,v)<c and cap>F('.388') and all(high(*e)>F('.474') for e in sides):
                possible = True
            # Project u+v onto each face normal. Then use Cauchy with i+j.
            s = (2+2*cap-4*h*h)*(1-h*h)
            assert s>=0
            scale = 10**21
            base = 2*h*h-F(math.isqrt(s.numerator*scale**2//s.denominator)+1,scale)
            weak = 2*c if cap<c else floor+c
            dot_lower = sum(max(low(w,u)+low(w,v),base,weak) for w in (i,j))
            lo = max(lo,F('-.726'),dot_lower**2/(4+4*cap)-1)
        if not possible:
            hi = min(hi,c)
        out[i,j] = (lo,hi)
    return out

for j,path in [(48736,'octa/Ashort.xz'),(47496,'chamber/h10s.xz'),(34744,'chamber/final.xz')]:
    key = r[j-1]
    E = graph(key)
    group = automorphisms(E)
    if j==48736:
        cuts = {e:(0,64) for e in E}
    else:
        precuts = restrict(root/f'edge3/w{j}.bin',key,E,group)
        cuts = restrict(root/f'move/iter{j}.bin',key,E,group,precuts)
    domain = implied(E,cuts,j!=48736)
    with lzma.open(root/path,'rt') as f:
        data = json.load(f)
    assert not data.get('marked') and not data.get('phase_forms')
    assert set(map(tuple,data['perms']))==set(group)
    full = {}
    for g in group:
        for record in data['pairs']:
            p = apply(g,(record['a'],record['b']))
            interval = (F(record['lo']),F(record['hi']))
            assert full.setdefault(p, interval)==interval
    assert set(full)==set(domain)==set(pairs)
    for p in pairs:
        a,d = full[p]
        l,u = domain[p]
        assert a<=l<u<=d,(j,p,a,l,u,d)
    faces = [t for t in combinations(V,3) if set(combinations(t,2))<=E]
    assert len(faces)==36 and all(sum(set(e)<=set(t) for t in faces)==2 for e in E)
    assert all(tuple(p) in E for p,_ in data['edge_forms'])
    triples = {tuple(sorted(g[z] for z in rec['t'])) for g in group for rec in data['triples']}
    assert triples==set(combinations(V,3))
    print("PASS",j,len(group),"automorphisms, 190 enclosing pair intervals, 36 supporting triangles, 1140 triples")
print("PASS auxiliary coverage and interval audit")
