"""N20 common-contact extension. Run with both compiled checker paths."""
from pathlib import Path
from fractions import Fraction as F
import json,sys,subprocess,tempfile
import polynomial,marked
if not __debug__: raise RuntimeError('Assertions required')
regular,pinned=[str(Path(s).resolve()) for s in sys.argv[1:]]
cases=[(425,["neg50","neg25"],[-50,-25]),(435,["z40","z435","z05","z25"],[-40,-20,5,25])]
for level,paths,knots in cases:
    for label,t in zip(paths,knots,strict=True):
        name=label+".json"
        data=json.loads(Path(name).read_text(),parse_float=F)
        assert data["t"]==F(t,1000) and data["theta"]==F(level,1000)
        assert data["normal"]==data["charge"]==0
        with tempfile.TemporaryDirectory(dir=Path(regular).parent) as work:
            fn=Path(work)/"unmarked"
            polynomial.run(name,fn)
            with fn.open() as inp:
                subprocess.run([regular],stdin=inp,check=True)
    for i in range(len(knots)-1):
        a,b=knots[i:i+2]
        f,g=paths[i:i+2]
        marked.run(f'{f}.json,{g}.json',marked.Q(a,1000),marked.Q(b,1000),0,exe=pinned)
    print("PASS threshold",F(level,1000),"common contact on",F(knots[0],1000),F(knots[-1],1000))
