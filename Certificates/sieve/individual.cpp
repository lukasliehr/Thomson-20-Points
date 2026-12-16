// Read every stored integer matrix in the order of the census partition.
#include <bit>
#include <cassert>
#include <cstdio>
#include <omp.h>
#include "legendre.cpp"
#include <array>
using namespace std;
#ifdef NDEBUG
#error Enable assertions
#endif
using Adj=array<uint32_t,20>;
using U=uint32_t;
using Slots=array<unsigned char,190>;

static int maxdegree(const Adj& g) {
  int mx=0, sum=0;
  for(int i=0;i<20;i++){
    int d=popcount(g[i]);
    assert(d>=4&&d<=8&&!(g[i]>>20)&&!(g[i]>>i&1));sum+=d;
    mx=max(mx,d);
  }
  assert(sum==108);return mx;
}
static Slots types(const Adj&g){
  U diag[20]={};
  for(int i=0;i<20;i++)for(unsigned j=0;j<i;j++){
    assert((g[i]>>j&1)==(g[j]>>i&1));
    if(g[i]>>j&1){
      U c=g[i]&g[j];assert(popcount(c)==2);
      int x=countr_zero(c),y=countr_zero(c&(c-1));assert(!(g[x]>>y&1));
      diag[x]|=1u<<y;diag[y]|=1u<<x;
    }
  }
  Slots out;int k=0;
  for(int i=0;i<20;i++)for(int j=i+1;j<20;j++){
    int c=min(4,popcount(g[i]&g[j]));
    bool q=diag[i]>>j&1;assert(!q||c>=2);
    out[k++]=(g[i]>>j&1)?0:1+c+4*q;
  }
  assert(k==190);return out;
}

using Factor = array<int16_t,500>;
constexpr int count_hulls = 13664;
static_assert(sizeof(Adj)==80 && sizeof(Factor)==1000);

#ifdef PROPOSE
#include "proposal.cpp"
// Only used to regenerate the archive. Every factor is checked in a separate build.
extern "C" void propose(const Adj *graphs, Factor *factors, const double *ends, int workers) {
  #pragma omp parallel for schedule(dynamic,16) num_threads(workers)
  for(int k=0;k<count_hulls;k++) {
    auto ids=types(graphs[k]);
    double v[500],box[380];
    for(int p=0;p<190;p++)
      for(int i=0;i<2;i++) box[2*p+i]=ends[2*ids[p]+i];
    minimize(box,v,85,120,105,.024,1);
    for(int i=0;i<500;i++){
      assert(abs(v[i])<1.);
      long h=lrint(v[i]*32768);
      assert(-32768<=h && h<=32767);
      factors[k][i]=int16_t(h);
    }
  }
}
#else
extern "C" int64_t validate(const Adj *graphs, const Factor *factors,
                            const int64_t *table, int workers) {
  const unsigned char ranks[]={9,3,4,3,2,4};
  int64_t least=INT64_MAX;
  #pragma omp parallel for reduction(min:least) num_threads(workers)
  for(int k=0;k<count_hulls;k++) {
    assert(maxdegree(graphs[k])<=7);
    auto ids=types(graphs[k]);
    auto lower=check_bound(6,224,10,table,ids.data(),ranks,
                           reinterpret_cast<const char*>(factors[k].data()),nullptr);
    least=min(least,lower);
  }
  return least;
}
#endif
