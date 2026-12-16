"""Generate or check the 13,664 integer factor records from the census partition."""
from pathlib import Path
import ctypes as ct
import sys
import numpy as np
from pilot import ds, table

if not __debug__:
    raise RuntimeError('Assertions required')
mode, directory, threads = sys.argv[1:]
work = Path(directory).resolve()
workers = int(threads)
assert 1 <= workers <= 64
n = 13664
graphs = np.fromfile(work/'early.bin', dtype='<u4')
assert graphs.size == n*20 and len(ds) == 10 and sys.byteorder == 'little'
path = work/'individual.bin'
if mode == 'propose':
    factors = np.empty((n,500),dtype='<i2')
    ends = np.array(ds, dtype=np.float64)
    run = ct.CDLL(str(work/'proposal.so')).propose
    run.argtypes = [ct.c_void_p]*3 + [ct.c_int]
    run.restype = None
    run(graphs.ctypes.data, factors.ctypes.data, ends.ctypes.data, workers)
    factors.tofile(path)
elif mode == 'check':
    assert path.stat().st_size == n*1000
    factors = np.fromfile(path,dtype='<i2')
    assert factors.size == n*500
    coef,rows = table.table(6,4,ds)
    assert rows == 224
    run = ct.CDLL(str(work/'individual.so')).validate
    run.argtypes = [ct.c_void_p,ct.c_void_p,ct.POINTER(ct.c_int64),ct.c_int]
    run.restype = ct.c_int64
    bound = run(graphs.ctypes.data, factors.ctypes.data, coef, workers)
    assert bound*10**9 > 150881568334*2**42
    print('PASS 13664 individual comparisons, least lower bound',bound,'/ 2^42')
else:
    raise ValueError(mode)
