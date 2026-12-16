"""Generate the interval-aware labelled harmonic checker from the face checker."""
from pathlib import Path
import sys
root = Path(__file__).resolve().parents[1]
src = (root / "trees/verify.cpp").read_text()
a=src.index('struct Bound {')
src=src[:a]+"""
static const i64* radial;
static const I* limits;
"""+src[a:]
a=src.index('          for(auto&r:raw[id])')
b=src.index('          total+=low>>18;',a)
src=src[:a]+"""
          // Entries floor (f,-2P1,...,-2P6) in units 2^-26 at j/4096.
          // An endpoint interpolation remainder bounds the whole interval.
          I a=limits[2*h],b=limits[2*h+1];
          assert(-4096<=a&&a<=b&&b<=1836);
          i64 curvature=3*Q;
          for(int l=1;l<7;l++)curvature+=abs(v[l])*(l-1)*l*(l+1)*(l+2)/4;
          loss+=(curvature+1)/2;
          for(int j=a;j<=b;j++){
             const i64 *r=radial+7*(j+4096);
             i64 t=-loss;for(int l=0;l<7;l++)t+=v[l]*r[l];
             low=min(low,t);
          }
"""+src[b:]
src=src.replace('const unsigned char*cuts){','const unsigned char*cuts,const int64_t*tab,const int32_t*domain){\n  cert::radial=tab;cert::limits=domain;')
src=src.replace('int step=64/layers[level].n','int step=128/layers[level].n')
src=src.replace('lo[j]=cuts[','lo[j]=2*cuts[').replace('hi[j]=cuts[','hi[j]=2*cuts[')
src=src.replace('hi[j]<=64','hi[j]<=128').replace('n==64&&cert::layers.back().n==64','(n==64||n==128)&&cert::layers.back().n>=n')
assert "int step=128/" in src and "2*cuts[2*f.id[j]+1]" in src
assert "const int32_t*domain" in src and "raw[id]" not in src
Path("checker.cpp").write_text(src)
