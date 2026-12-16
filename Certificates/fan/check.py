from geometry import *
if not __debug__:raise RuntimeError('Assertions required')
def verify(j,src):
    T=install(j)
    from compact import check16,unpack
    check16.use_gmpy2()
    ct=unpack(src)
    assert ct.event is None and not hasattr(ct,"phase")
    assert ct.sizes==[1]*20 and sorted(ct.edges)==c.pairs and len(ct.triples)==1140
    for e,(lo,hi) in zip(c.pairs,bounds(T),strict=True):
        p=ct.pair[e]
        assert not any(p['extra']) and check16.as_fraction(p['lo'])<=lo<hi<=check16.as_fraction(p['hi'])
    B=check16.as_fraction(check16.verify(ct)['bound'])
    print(j,check16.dec_floor(B,18),flush=True)
    assert B>Q(150881568334,10**9)
    print("PASS whole graph",j)
if __name__=="__main__":verify(int(sys.argv[1]),Path(sys.argv[2]))
