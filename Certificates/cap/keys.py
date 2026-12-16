"""Cross-check the common source of every row hypothesis."""
import sys
from pathlib import Path
if not __debug__:raise RuntimeError('Assertions required')
root=Path(__file__).resolve().parents[1]
def graph_keys(file):
    b=file.read_bytes()
    assert len(b)%34==0
    v=b.splitlines()
    assert all(len(s)==33 for s in v) and b==b''.join(k+b'\n' for k in v) and len(set(v))==len(v)
    return v
R=graph_keys(root/'sieve/remaining.g6')
assert len(R)==91536
K=[34744,47496,48704,48705,48736]
assert graph_keys(root/'day/remaining.g6')==[R[j-1] for j in [34560]+K]
assert graph_keys(root/'day/open.g6')==[R[j-1] for j in K]
for j in K:
    h=R[j-1]
    if j in (34744,47496):
        for path in [root/'edge3'/f'w{j}.bin',root/'move'/f'iter{j}.bin']:
            assert path.read_bytes()[:34]==h+b'\n'
    if j in (48704,48705):
        assert (root/'rankend/certs'/f'second{j-48700}.bin').read_bytes()[:34]==h+b'\n'
    print('covered source key',j,h.decode())
print('PASS all five row hypotheses agree with the census ledger')
