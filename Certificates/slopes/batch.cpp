// One fixed-size graph6 list, one whole-hull comparison or a zero tag per row.
#include "verify.cpp"
#include <omp.h>
#include <string>
#include <cstdlib>
#include <cstring>
#include <chrono>
#include <cstdio>
using namespace std;
extern "C" int prepare(double*,int);
extern "C" double fit(const unsigned char*,const unsigned char*,double*,int,int,int,int,double,double,double,const double*);
#ifdef CASCADE
extern "C" int first_prepare(double*,int);
extern "C" double first_fit(const unsigned char*,const unsigned char*,double*,int,int,int,int,double,double,double,const double*);
#endif
namespace run20 {
using Key=array<unsigned char,34>;
using Factor=array<int32_t,952>;
using cert::i64;
constexpr int block=128;
constexpr i64 reject=INT64_MIN;
static bool accepted(i64 lower){return cert::wide(lower)*1000000000>cert::wide(150881568334LL)*cert::UNIT;}
constexpr double zeroes[190*40]={};
bool roundfactors(double *d,Factor&x){
 for(int i=0;i<952;i++){
    double z=d[i]*(i<500?2097152.:i<520?67108864.:i<736?268435456.:67108864.);
    if(!(fabs(z)<2147483647.))return false;
    x[i]=lrint(z);
 }
 return true;
}
i64 process(const Key& row,Factor&x,int mode,int stage,int nmax,int steps){
   cert::Graph g; g.decode(row.data());cert::Bound b;
   if(mode==0){
      double d[952]={};
      #ifdef CASCADE
      first_fit(g.slots,g.order,d,1,110,150,190,-.15,.095,0.,zeroes);
      fill(d+736,d+952,.002);
      double s=fit(g.slots,g.order,d,0,5,6,6,-.045,.1,1.8,zeroes);
      #else
      double s=fit(g.slots,g.order,d,1,steps,2*steps,2*steps,-.139,.095,0.,zeroes);
      #endif
      if(!(s>0)||!roundfactors(d,x))return reject;
   }
   if(mode==1 && !stage)return reject;
   return b.test(g,x.data(),nmax);
}
}
int main(int argc,char**argv){
 using namespace run20;
 if(argc!=9){fprintf(stderr,"usage: screen table graph6 proof queue workers mode maxn steps\n");return 2;}
 int workers=atoi(argv[5]),mode=atoi(argv[6]),nmax=atoi(argv[7]),steps=atoi(argv[8]);
 assert(workers>0&&workers<=64&&(mode==0||mode==1)&&nmax>=16&&steps>0);
 cert::read(argv[1]);
 double endpoints[20];
 auto add=[&](int i,double lo,double hi){endpoints[2*i]=lo;endpoints[2*i+1]=hi;};
 add(0,.273608,.778);add(1,-1,.025);
 for(int i=0;i<8;i++){int c=i%4+1;add(i+2,i>=5?-.726:2*c*.273608*.273608/(1+(c-1)*.778)-1,i<5?.355:i==5?.447:.365);}
 assert(prepare(endpoints,0)==952);
 #ifdef CASCADE
 assert(first_prepare(endpoints,0)==736);
 #endif
 FILE*in=fopen(argv[2],"rb"),*certs=fopen(argv[3],mode==0?"wb":"rb"),*q=fopen(argv[4],"wb");
 assert(in&&certs&&q);
 vector<Key> rows(block); vector<Factor> factors(block);vector<i64> results(block);
 vector<unsigned char> flags(block);
 int total=0,passed=0; i64 low=INT64_MAX; double start=omp_get_wtime();
 for(;;){
   size_t n=fread(rows.data(),1,34*block,in);
   assert(n%34==0);
   if(!n){assert(feof(in)&&!ferror(in)); break;}
   int m=n/34;
   if(mode==1)for(int k=0;k<m;k++){
     int tag=fgetc(certs);assert(tag==0||tag==1);flags[k]=tag;
     if(tag)assert(fread(&factors[k],sizeof(Factor),1,certs)==1);
   }
   #pragma omp parallel for schedule(dynamic,2) num_threads(workers)
   for(int k=0;k<m;k++)results[k]=process(rows[k],factors[k],mode,flags[k],nmax,steps);
   for(int k=0;k<m;k++){
     bool ok=accepted(results[k]);
     if(mode==1)assert(int(ok)==flags[k]);
     else{
        assert(fputc(int(ok),certs)!=EOF);
        if(ok)assert(fwrite(&factors[k],sizeof(Factor),1,certs)==1);
     }
     if(ok){low=min(low,results[k]);passed++;}
     else assert(fwrite(rows[k].data(),1,34,q)==34);
   }
   total+=m;
   if(mode==0){assert(!fflush(certs));assert(!fflush(q));}
   if(total%(4*block)==0||m<block){
      printf("tested %d closed %d open %d seconds %.3f\n",total,passed,total-passed,omp_get_wtime()-start);fflush(stdout);
   }
 }
 if(mode==1)assert(fgetc(certs)==EOF&&feof(certs)&&!ferror(certs));
 assert(!fclose(certs)&&!fclose(q)&&!fclose(in));
 printf("PASS mode %d tested %d excluded %d unresolved %d least %lld / 2^36 seconds %.3f\n",
       mode,total,passed,total-passed,(long long)low,omp_get_wtime()-start);
}
