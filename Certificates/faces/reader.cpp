// Standalone proof reader. No fitting routines or numerical optimization.
#ifdef PRICED
#include "../slopes/verify.cpp"
#else
#include "verify.cpp"
#endif
#include <omp.h>
int main(int argc,char**argv){
 using namespace cert;
 if(argc!=6){fprintf(stderr,"reader table keys witnesses unresolved workers\n");return 2;}
 int n=atoi(argv[5]);assert(n>0&&n<=64);
 read(argv[1]);assert(layers.back().n==64);
 FILE *f=fopen(argv[2],"rb"),*w=fopen(argv[3],"rb"),*o=fopen(argv[4],"wb");
 assert(f&&w&&o);
 constexpr int batch=256;
 vector<array<unsigned char,34>> keys(batch);
 vector<array<I,L>> data(batch);
 int flags[batch];i64 values[batch];int total=0,passed=0;i64 least=INT64_MAX;
 double start=omp_get_wtime();
 for(;;) {
    auto nr=fread(keys.data(),1,34*batch,f);
    if(!nr){assert(feof(f)&&!ferror(f));break;}
    assert(nr%34==0);
    int m=nr/34;
    for(int k=0;k<m;k++){
        flags[k]=fgetc(w);assert(flags[k]==0||flags[k]==1);
        if(flags[k])assert(fread(data[k].data(),sizeof(I),L,w)==L);
    }
    #pragma omp parallel for schedule(dynamic,2) num_threads(n)
    for(int k=0;k<m;k++)if(flags[k]){
       Graph g;g.decode(keys[k].data());Bound b;
       values[k]=b.test(g,data[k].data(),64);
       assert(wide(values[k])*1000000000>wide(150881568334LL)*UNIT);
    }
    for(int k=0;k<m;k++){
       if(flags[k]){least=min(least,values[k]);passed++;}
       else assert(fwrite(keys[k].data(),1,34,o)==34);
    }
    total+=m;
 }
 assert(fgetc(w)==EOF&&feof(w)&&!ferror(w));
 assert(!fclose(w)&&!fclose(f)&&!fclose(o));
 printf("PASS width %d input %d excluded %d retained %d least %lld / 2^36 time %.2f seconds\n",L,total,passed,total-passed,(long long)least,omp_get_wtime()-start);
}
