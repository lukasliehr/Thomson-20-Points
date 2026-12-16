"""Generate compact exception streams or assemble complete input for exact face checking."""
from pathlib import Path
import lzma,sys
if not __debug__:raise RuntimeError('Assertions required')
base=Path(__file__).parent.resolve().parent
phase,stage=sys.argv[1:3]
assert phase in ('faces','slopes')
w=4*(736 if phase=='faces' else 952)
def cases(file):
    raw=file.read_bytes();K=raw.splitlines()
    assert len(set(K))==len(K) and all(len(r)==33 for r in K) and raw==b''.join(r+b'\n' for r in K)
    return K
prior=cases(base/'faces'/('V5.g6' if phase=='faces' else 'V5open.g6'))
tail=cases(base/phase/'V5open.g6');R=set(tail)
assert tail==[k for k in prior if k in R]
active=[k for k in prior if k not in R]
target=base/'minimal'/(phase+'.xz')
def read(arr,K):
    ofs=0;out={}
    for k in K:
        q=arr[ofs];ofs+=1;assert q in (0,1)
        if q:out[k]=arr[ofs:ofs+w];ofs+=w
    assert ofs==len(arr)
    return out
if stage=='prep':
    Path('active.g6').write_bytes(b''.join(k+b'\n' for k in active))
else:
    trial=read(Path('trial.bin').read_bytes(),active)
    if stage=='save':
        orig=read(lzma.decompress((base.parent/'Witnesses'/(phase+'.bin.xz')).read_bytes()),prior)
        assert set(orig)==set(active)
        fail=[k for k in active if k not in trial]
        print('estimated witnesses',len(trial),'exact stored exceptions',len(fail),'byte-identical',sum(orig[k]==v for k,v in trial.items()))
        target.write_bytes(lzma.compress(b''.join(k+orig[k] for k in fail),preset=2))
    else:assert stage=='load'
    raw=lzma.decompress(target.read_bytes());assert len(raw)%(33+w)==0
    extras={raw[i:i+33]:raw[i+33:i+33+w] for i in range(0,len(raw),33+w)}
    trial.update(extras)
    print(phase,'covered',len(trial),'expected',len(active),'stored',len(extras),flush=True)
    assert set(trial)==set(active)
    Path('rebuilt.bin').write_bytes(b''.join(b'\0' if k in R else b'\1'+trial[k] for k in prior))
