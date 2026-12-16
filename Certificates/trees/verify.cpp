// Fixed-point leaf checker for coupled triangle and Legendre bounds.
#include <cstdint>
#include <cassert>
#include <algorithm>
#include <vector>
#include <bit>
#include <array>
#include <cstdio>
#include <cmath>
#include <cstring>
#include <cstdlib>
#include <limits>
#ifdef NDEBUG
#error Enable assertions
#endif
namespace cert {
using namespace std;
using i64=int64_t;
using wide=__int128;
using I=int32_t;
using U=uint32_t;
using byte=unsigned char;
constexpr i64 Q=i64(1)<<28, UNIT=i64(1)<<36;
constexpr int N=20,P=190,K=6,F=36,H=4,L=952;
constexpr int rr[]={0,9,12,16,19,21,25};
struct Vertex {I theta[3],r,cosine[12];};
struct Error {I s,pos[3],neg[3],dihed[12];};
struct Tab {i64 c[7][11];};
struct Layer {
  int n;
  vector<Vertex> nodes;
  vector<Error> costs;
  vector<Tab> leg;
  const Vertex& point(int x,int y,int z) const{return nodes[(x*(n+1)+y)*(n+1)+z];}
};
vector<Layer> layers;
i64 raw[10][448][7];
void read(const char*file){
 FILE*f=fopen(file,"rb");assert(f);
 int n;assert(fread(&n,4,1,f)==1);assert(n==16||n==32||n==64||n==128);
 assert(fread(raw,sizeof(raw),1,f)==1);
 for(auto&a:raw)for(auto&r:a)for(auto v:r)assert(v>=-Q&&v<=Q);
 layers.clear();
 for(int k=8;k<=n;k*=2){
  Layer a;a.n=k;
  a.leg.resize(k);
  a.nodes.resize((k+1)*(k+1)*(k+1));a.costs.resize(k*k*k);
  assert(fread(a.leg.data(),sizeof(Tab),k,f)==(unsigned)k);
  assert(fread(a.nodes.data(),sizeof(Vertex),a.nodes.size(),f)==a.nodes.size());
  assert(fread(a.costs.data(),sizeof(Error),a.costs.size(),f)==a.costs.size());
  for(auto&t:a.leg)for(auto&r:t.c)for(auto v:r)assert(v>=-Q&&v<=Q);
  for(auto&v:a.nodes){for(I x:v.cosine)assert(x>-(1<<27)&&x<(1<<27));for(I x:v.theta)assert(0<=x&&x<(1<<27));assert(v.r>-(1<<27)&&v.r<(1<<27));}
  for(auto&e:a.costs)if(e.s>=0){
    assert(e.s<(1<<27));
    for(I x:e.dihed)assert(x>=0&&x<(1<<28));for(I x:e.pos)assert(x>=0&&x<(1<<28));
    for(I x:e.neg)assert(x>=0&&x<(1<<28));
  }
  layers.push_back(std::move(a));
 }
 assert(fgetc(f)==EOF&&feof(f));assert(!fclose(f));
}
struct Triangle {int id[3],sg[3],v[3];};
struct Graph {
 U b[20]={};
 byte slots[190],order[216];
 int edge[190];
 Triangle tri[36];
 int degree[20];
 void decode(const byte*s){
   assert(s[0]=='S'&&s[33]==10&&((s[32]-63)&3)==0);
   for(int j=0,k=0;j<N;j++)for(int i=0;i<j;++i,++k){
     int c=s[1+k/6]-63;assert(0<=c&&c<=63);
     if((c>>(5-k%6))&1){b[i]|=1u<<j;b[j]|=1u<<i;}
   }
   U diag[20]={};int h=0,lookup[20][20]={};
   for(int i=0,k=0;i<N;i++){
     degree[i]=popcount(b[i]);assert(degree[i]>=4&&degree[i]<=7);
     for(int j=i+1;j<N;++j,++k){
       lookup[i][j]=lookup[j][i]=k;
       if(b[i]>>j&1){
         U c=b[i]&b[j];assert(popcount(c)==2);
         int x=countr_zero(c),y=countr_zero(c&(c-1));assert(!(b[x]>>y&1));
         diag[x]|=1u<<y;diag[y]|=1u<<x;
         edge[k]=h++;
       }else edge[k]=-1;
     }
   }
   assert(h==54);
   for(int i=0,k=0;i<N;i++)for(int j=i+1;j<N;j++,k++){
     int c=min(4,popcount(b[i]&b[j]));
     slots[k]=edge[k]>=0?0:1+c+4*((diag[i]>>j)&1);
   }
   int f=0,seen[54]={};
   for(int i=0;i<20;i++)for(int j=0;j<i;j++)if(b[i]>>j&1)
    for(int k=0;k<j;k++)if((b[i]&b[j])>>k&1){
      assert(f<36);
      int a[3]={i,j,k};
      for(int m=0;m<3;m++){
        int id=lookup[a[(m+1)%3]][a[(m+2)%3]],e=edge[id];assert(e>=0);
        order[6*f+2*m]=id;order[6*f+2*m+1]=a[m];
        tri[f].id[m]=e;tri[f].v[m]=a[m];tri[f].sg[m]=seen[e]++;
      }
      f++;
    }
   assert(f==36);
   for(int i:seen)assert(i==2);
 }
};
struct Line {i64 t[2];};
struct Bound {
 Line lines[54][2][248]; // 8+16+32+64+128
 i64 best,mu[3],lambda[12];int limit;
 const Line* a[3];
 long visits=0;
 const byte *cuts=nullptr;
 int lo[3],hi[3];
 i64 cell(int level,int x,int y,int z){
    visits++;
    auto& l=layers[level];int n=l.n;
    auto& err=l.costs[(x*n+y)*n+z];if(err.s<0)return INT64_MAX;
    i64 loss=0;
    for(int j=0;j<3;j++)loss+=abs(mu[j])*(mu[j]>0?err.pos[j]:err.neg[j]);
    for(int k=0;k<12;k++)loss+=lambda[k]*err.dihed[k];
    int off=n-8;auto&ax=a[0][off+x];auto&ay=a[1][off+y];auto&az=a[2][off+z];
    i64 g[8],r[8],low=INT64_MAX;int imin=0;
    for(int i=0;i<8;i++){
        auto&v=l.point(x+(i&1),y+(i>>1&1),z+(i>>2));
        i64 ang=mu[0]*v.theta[0]+mu[1]*v.theta[1]+mu[2]*v.theta[2]-loss;
        for(int k=0;k<12;k++)ang-=lambda[k]*v.cosine[k];
        g[i]=ax.t[i&1]+ay.t[i>>1&1]+az.t[i>>2]+(ang>>14);
        r[i]=i64(v.r)+err.s;
        if(g[i]<low){low=g[i];imin=i;}
    }
    if(low>=best||r[imin]>=0)return low;
    // The true barycentric weights have sum 1 and weighted R >=0.
    // Vertices of this polytope are pure points or two-point interpolations.
    low=INT64_MAX;
    for(int i=0;i<8;i++)if(r[i]>=0){
        low=min(low,g[i]);
        for(int j=0;j<8;j++)if(r[j]<0&&g[j]<g[i]){
            wide z1=wide(g[i])*(-r[j])+wide(g[j])*r[i];
            i64 den=r[i]-r[j];
            i64 zz=(z1-(z1<0?den-1:0))/den;
            low=min(low,zz);
        }
    }
    return low;
 }
 void visit(int level,int x,int y,int z){
    int step=64/layers[level].n;
    if((x+1)*step<=lo[0] || x*step>=hi[0] || (y+1)*step<=lo[1] || y*step>=hi[1] || (z+1)*step<=lo[2] || z*step>=hi[2])return;
    i64 lo=cell(level,x,y,z);
    if(lo>=best)return;
    if(level==limit){best=lo;return;}
    for(int c=0;c<8;c++)visit(level+1,x*2+(c&1),y*2+(c>>1&1),z*2+(c>>2));
 }
 bool edge(int idx,const i64* coeff,const I *shift){
    for(int side=0;side<2;side++){
        i64 z[11],loss=6*(1<<26),norm=0;
        copy(coeff,coeff+7,z);
        for(int k=0;k<4;k++)z[7+k]=i64(shift[k])*(side?1:-1);
        for(i64 t:z){loss-=min(i64(0),t);norm+=abs(t);}
        if(norm>12*Q)return false;
        for(int h=0;h<=limit;h++){
            int n=layers[h].n;
            for(int i=0;i<n;i++){
                auto&t=layers[h].leg[i];i64 g[7];
                for(int k=0;k<7;k++){
                    i64 s=-loss;for(int u=0;u<11;u++)s+=t.c[k][u]*z[u];
                    g[k]=s>>18;
                }
                i64 adj=0;
                for(int k=1;k<6;k++)adj=min(adj,(6*g[k]-(6-k)*g[0]-k*g[6]-5)/6);
                lines[idx][side][n-8+i]={{g[0]+adj,g[6]+adj}};
            }
        }
    }
    return true;
 }
 i64 test(const Graph& graph,const I *X,int maxn){
    limit=0;
    while(limit+1<int(layers.size())&&layers[limit].n<maxn)limit++;
    wide total=0;
    for(int i=0;i<500;i++){
       if(X[i]<-(1<<21)||X[i]>(1<<21))return -INT64_MAX;
       total-=i64(X[i])*X[i];  // scaled by 2^42
    }
    total>>=6;
    for(int i=0;i<20;i++){
        i64 k=X[500+i];if(abs(k)>1<<26)return -INT64_MAX;
        total-=((wide(k)*(k>=0?6746518853LL:6746518852LL)+((1<<20)-1))>>20);
    }
    for(int i=0,h=0;i<N;i++)for(int j=i+1;j<N;j++,h++){
        i64 v[7]={Q},norm=Q,loss=12*(1<<26);
        for(int l=0;l<K;l++){
            i64 z=0;
            for(int t=rr[l];t<rr[l+1];t++)z+=i64(X[t*N+i])*X[t*N+j];
            v[l+1]=z>>14;norm+=abs(v[l+1]);loss-=min(i64(0),v[l+1]);
        }
        if(norm>12*Q)return -INT64_MAX;
        int id=graph.slots[h];
        if(!id){
          if(!edge(graph.edge[h],v,X+520+4*graph.edge[h]))return -INT64_MAX;
        }else{
          i64 low=INT64_MAX;
          for(auto&r:raw[id]){
             i64 t=-loss;for(int l=0;l<7;l++)t+=v[l]*r[l];
             low=min(low,t);
          }
          total+=low>>18;
        }
    }
    for(auto&f:graph.tri){
       best=INT64_MAX;
       for(int j=0;j<3;j++){mu[j]=X[500+f.v[j]];a[j]=lines[f.id[j]][f.sg[j]];}
       for(int j=0;j<12;j++){i64 t=X[736+4*f.id[j/4]+j%4]; if(t<0||t>(1<<26))return -INT64_MAX;lambda[j]=t;}
       for(int j=0;j<3;j++){lo[j]=cuts[2*f.id[j]];hi[j]=cuts[2*f.id[j]+1];assert(0<=lo[j]&&lo[j]<hi[j]&&hi[j]<=64);}
       for(int x=0;x<8;x++)for(int y=0;y<8;y++)for(int z=0;z<8;z++)visit(0,x,y,z);
       if(best==INT64_MAX)return INT64_MAX;total+=best;
    }
    assert(total>-(wide(1)<<60)&&total<(wide(1)<<60));return total;
 }
};
}
extern "C" void load_table(const char* file){cert::read(file);}
extern "C" int64_t replay(const unsigned char*key,const int32_t*X,int n,int64_t*stats,const unsigned char*cuts){
  cert::Graph g;g.decode(key);cert::Bound b;
  b.cuts=cuts;assert(n==64&&cert::layers.back().n==64);auto r=b.test(g,X,n);stats[0]=b.visits;return r;
}
