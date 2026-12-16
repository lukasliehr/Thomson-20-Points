"""Partition the checked adjacency input by the cases covered in other stages."""
from pathlib import Path
import lzma, struct, sys
if not __debug__:
    raise RuntimeError("Enable assertions")
root = Path(__file__).resolve().parents[1]
dst = Path(sys.argv[1])
raw = lzma.decompress((root/'leaner/accepted.bin.xz').read_bytes())
assert len(raw)==33493*80
faces = (root/'faces/V5.g6').read_bytes().splitlines(keepends=True)
later = set(faces)
assert len(later)==len(faces)==19825
pilot = {f.read_bytes()[:33]+b'\n':f for f in (root/'sieve/trees').glob('*.bin')}
# This pairing has exactly the order of the bits in graph6.
bits = [(i,j) for j in range(20) for i in range(j)]
used = set()
with (dst/'early.bin').open('wb') as out:
    for m in struct.iter_unpack('<20I',raw):
        z = [63]*32
        for k,(i,j) in enumerate(bits):
            z[k//6] += ((m[i]>>j)&1)<<(5-k%6)
        key = b'S'+bytes(z)+b'\n'
        assert key not in used
        used.add(key)
        if key in later:
            continue
        if key in pilot:
            f = pilot[key]
            (dst/'trees'/f.name).write_bytes(f.read_bytes())
        else:
            out.write(struct.pack('<20I',*m))
assert later<=used and len(used&pilot.keys())==4 and not later&pilot.keys()
assert (dst/'early.bin').stat().st_size==13664*80
print("PASS 33493 distinct matrices partitioned into 13664 individual comparisons, 4 pilot trees and 19825 face cases")
