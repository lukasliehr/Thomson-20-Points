#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
#ifndef GRID
#define GRID 10
#endif
#ifndef DEG
#define DEG 4
#endif
#ifndef ORDER
#define ORDER 6
#endif
namespace{
constexpr int N=20,P=190,K=ORDER,M=40,T=GRID,H=DEG;
constexpr int sumr[]={0,9,12,16,19,21,25,28,30,32,34,36,38};
#ifndef RATE
#define RATE 4
#endif
constexpr int D=RATE;
constexpr int NF=N*sumr[K], NF0=NF+N+54*H,L=NF0+54*D,history=22;
using arr=array<double,L>;
struct Basis{
    double b[K+1][M],z[M];
    void make(int e,double lo,double hi){
        for(int p=0;p<M;++p){
            double t=lo+(hi-lo)*p/(M-1);
            if(e){
               t=.273608+(.778-.273608)*min(p,T-1)/(T-1);
               if(T==25)t=std::min(t,.778);
            }
            z[p]=t;
            b[0][p]=-1/sqrt(2-2*t);
            b[1][p]=2*t;
            b[2][p]=3*t*t-1;
            for(int j=2;j<K;++j) b[j+1][p]=((2*j+1)*t*b[j][p]-j*b[j-1][p])/(j+1);
        }
    }
};
Basis grids[10];
constexpr int G=T*T*T;
constexpr int ACTIVE=160;
struct Active { int size; int ix[ACTIVE]; };

alignas(64) double th[3][G],cheb[T][H],dih[3][G],basis[T][D];
int ix[3][G],ng;
struct Edge { int tag,i,j,h; };
struct Face { int idx[3],v[3],sg[3]; };
struct Model {
    Edge ed[P]; Face fc[36]; Active active[36]; int calls=0,mode=0;
    arr anchor;double reg=0;
    double scale[L],mu;
    arr best;
    double record;
    double stop;
    const double*extra;double base;
    void init(const unsigned char* slots,const unsigned char* desc){
        int k=0,h=0;
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++,k++){
            int t=slots[k];
            ed[k]={t,i,j,t==0?h++:-1};
        }
        assert(h==54);
        int sg[54]={};
        for(auto&f:fc)for(int a=0;a<3;a++){
            f.idx[a]=ed[*desc++].h;f.v[a]=*desc++;
            f.sg[a]=++sg[f.idx[a]]==1?1:-1;
        }
        record=1e9;
    }
    template<int D> double soft(double* y,int n,double* g,double&bound)const{
        double m=*max_element(y,y+n);
        bound+=m;
        double shift=m-mu;
        int ids[D],count=0;
        for(int r=0;r<n;r++){
            ids[count]=r;
            count+=y[r]>shift;
        }
        for(int it=0;it<10;it++){
            double s=0;int q=0;
            for(int p=0;p<count;p++){double a=y[ids[p]]-shift;s+=max(0.,a);q+=a>0;}
            shift+=(s-mu)/max(1,q);
            if(count==1)break;
            if(it&&abs(s-mu)<mu*1e-8)break;
        }
        double val=0;
        for(int p=0;p<count;p++){
            int r=ids[p];
            double t=max(0.,(y[r]-shift)/mu);
            g[r]=t;val+=t*(y[r]-.5*mu*t);
        }
        return val;
    }
    double eval(const arr& x,arr&g){
        arr F;
        double value=150.881568334-base;
        for(int k=0;k<NF;k++){F[k]=scale[k]*x[k];g[k]=2*F[k];value+=F[k]*F[k];}
        for(int k=NF0;k<L;k++){F[k]=x[k]*x[k]*scale[k];g[k]=0;}
        for(int k=NF;k<NF0;k++){F[k]=x[k]*scale[k];g[k]=k<NF+20?2*M_PI:0.;value+=g[k]*F[k];}
        double bound=value;
        alignas(64) double cost[54][T],shift[54][T],wt[54][T]={},dual[54][T]={};
        for(int k=0;k<P;k++){
            auto e=ed[k];int i=e.i,j=e.j;
            auto&w=grids[e.tag].b;
            alignas(64) double y[M];
            for(int p=0;p<M;p++)y[p]=w[0][p]-extra[k*M+p];
            for(int l=0;l<K;l++){
                double a=0;
                for(int t=sumr[l];t<sumr[l+1];t++)a+=F[N*t+i]*F[N*t+j];
                for(int p=0;p<M;p++)y[p]+=w[l+1][p]*a;
            }
            if(!e.tag){
              for(int p=0;p<T;p++){
                cost[e.h][p]=.5*y[p];
                double s=0;for(int u=0;u<H;u++)s+=F[NF+N+e.h*H+u]*cheb[p][u];
                shift[e.h][p]=s;
              }
            }else{
                double prob[M]={};
                value+=soft<M>(y,M,prob,bound);
                grad(e,prob,M,g,F);
            }
        }
        for(auto& f:fc){
            alignas(64) double C[3][T],a[3],y[G],prob[G];
            for(int i=0;i<3;i++){
                int k=f.idx[i];a[i]=F[NF+f.v[i]];
                for(int p=0;p<T;p++)C[i][p]=cost[k][p]+f.sg[i]*shift[k][p];
            }
            double penalty[3][T];
            for(int i=0;i<3;i++)for(int p=0;p<T;p++){
                 double v=0;
                 for(int j=0;j<D;j++)v+=F[NF0+f.idx[i]*D+j]*basis[p][j];
                 penalty[i][p]=v;
            }
            auto&bag=active[&f-fc];
            double cut=0;
            auto evaluate=[&](int r){return C[0][ix[0][r]]+C[1][ix[1][r]]+C[2][ix[2][r]]-th[0][r]*a[0]-th[1][r]*a[1]-th[2][r]*a[2]+penalty[0][ix[0][r]]*dih[0][r]+penalty[1][ix[1][r]]*dih[1][r]+penalty[2][ix[2][r]]*dih[2][r];};
            int nr;
            if(mode==1){
                double m=-1e30;
                #pragma omp simd reduction(max:m)
                for(int r=0;r<ng;r++){y[r]=evaluate(r);m=max(m,y[r]);}
                cut=m-4*mu-.00036;
                // Keep good old constraints. Refresh with diverse new ones.
                int cache[ACTIVE],nc=0;
                for(int r=0;r<bag.size;r++)if(y[bag.ix[r]]>m-8*mu-.0015)cache[nc++]=bag.ix[r];
                pair<double,int> pick[G]; int count=0;
                for(int r=0;r<ng;r++)if(y[r]>=cut)pick[count++]={-y[r],r};
                if(count>240){nth_element(pick,pick+240,pick+count);count=240;}
                sort(pick,pick+count);
                bag.size=0;
                for(int z=0;z<count&&bag.size<80;z++){
                   int r=pick[z].second;
                   bool match=false;
                   for(int j=0;j<bag.size;j++){
                     int u=bag.ix[j];
                     if(max({abs(ix[0][r]-ix[0][u]),abs(ix[1][r]-ix[1][u]),abs(ix[2][r]-ix[2][u])})<2){match=true;break;}
                   }
                   if(!match)bag.ix[bag.size++]=r;
                }
                for(int k=0;k<nc&&bag.size<110;k++){
                    int r=cache[k];
                    if(find(bag.ix,bag.ix+bag.size,r)==bag.ix+bag.size)bag.ix[bag.size++]=r;
                }
                for(int k=0;k<min(count,48)&&bag.size<ACTIVE;k++){
                    int r=pick[k].second;
                    if(find(bag.ix,bag.ix+bag.size,r)==bag.ix+bag.size)bag.ix[bag.size++]=r;
                }
                nr=ng;
            }else{
                nr=bag.size;
                for(int r=0;r<nr;r++)y[r]=evaluate(bag.ix[r]);
            }
            double mx=*max_element(y,y+nr);
            int nn=0,tmp[G];
            for(int z=0;z<nr;z++){
                if(y[z]>=mx-mu){tmp[nn]=mode==1?z:bag.ix[z];y[nn++]=y[z];}
            }
            assert(nn>0&&nn<=G);
            fill(prob,prob+nn,0.);
            value+=soft<G>(y,nn,prob,bound);
            for(int z=0;z<nn;z++)if(prob[z]){
                int r=tmp[z];
                double h=prob[z];
                for(int i=0;i<3;i++){
                    int k=f.idx[i],j=ix[i][r];
                    g[NF+f.v[i]]-=h*th[i][r];
                    for(int z=0;z<D;z++)g[NF0+k*D+z]+=h*basis[j][z]*dih[i][r];
                    wt[k][j]+=.5*h;dual[k][j]+=h*f.sg[i];
                }
            }
        }
        for(auto&e:ed)if(!e.tag){
            grad(e,wt[e.h],T,g,F);
            for(int u=0;u<H;u++){
                double q=0;for(int p=0;p<T;p++)q+=dual[e.h][p]*cheb[p][u];
                g[NF+N+e.h*H+u]=q;
            }
        }
        for(int k=0;k<L;k++)g[k]*=scale[k]*(k>=NF0?2*x[k]:1);
        if(reg>0)for(int j=0;j<L;j++){
             g[j]+=reg*(x[j]-anchor[j]);
             value+=.5*reg*pow(x[j]-anchor[j],2);
         }
         if(mode==1&&bound<record){record=bound;best=F;}
        return value;
    }
    void grad(Edge e,double *p,int n,arr&g,const arr&F){
        for(int l=0;l<K;l++){
            double q=0;
            for(int r=0;r<n;r++)q+=p[r]*grids[e.tag].b[l+1][r];
            for(int t=sumr[l];t<sumr[l+1];t++){
                g[N*t+e.i]+=q*F[N*t+e.j];g[N*t+e.j]+=q*F[N*t+e.i];
            }
        }
    }
};
double dot(const arr& a, const arr& b){
    return inner_product(a.begin(),a.end(),b.begin(),0.);
}
struct Step{ arr s,y; double rho,a; };
int lbfgs(Model &m,arr&x,int maxit){
   constexpr int h=history;
   Step pairs[h];
   double rate=.01;
   arr g,u,y,w;
   double v=m.eval(x,g);
   int begin=0,end=0,n=1;
   for(int it=0;it<maxit;++it){
       if(m.record<m.stop)break;
       u=g;
       for(int t=end;t>begin;--t){
           auto &p=pairs[(t-1)%h];
           p.a=dot(p.s,u)*p.rho;
           for(int i=0;i<L;++i)u[i]-=p.a*p.y[i];
       }
       for(double &s:u)s*=rate;
       for(int t=begin;t<end;++t){
           auto &p=pairs[t%h];
           double a=p.a-dot(p.y,u)*p.rho;
           for(int i=0;i<L;++i)u[i]+=p.s[i]*a;
       }
       double dn=dot(u,g),step=1.;
       double q=0;
       for(int j=0;j<20;++j){
           for(int i=0;i<L;++i)y[i]=x[i]-step*u[i];
           q=m.eval(y,w);++n;
           if(q<=v-.0001*step*dn)break;
           step*=max(.05,.5*step*dn/(q-v+step*dn));
       }
       Step &p=pairs[end%h];if(end-begin>=h)begin++;
       for(int i=0;i<L;++i){
          p.s[i]=y[i]-x[i];p.y[i]=w[i]-g[i];
       }
       double a=dot(p.s,p.y);
       if(a>1.e-16){
          p.rho=1./a;end++;rate=a/dot(p.y,p.y);
       }
       x=y;g=w;v=q;
   }
   return n;
}
}
extern "C" int prepare(double* ds,int relaxed){
    for(int i=0;i<10;i++)grids[i].make(i==0,ds[2*i],ds[2*i+1]);
    for(int i=0;i<T;i++){
        double t=std::clamp((2*grids[0].z[i]-.273608-.778)/(.778-.273608),-1.,1.);
        for(int j=0;j<H;j++)cheb[i][j]=cos((j+1)*acos(t));
        double z=(1-t)*.5;
        for(int j=0;j<D;j++)basis[i][j]=pow(z,1+j*2);
    }
    ng=0;
    for(int i=0;i<T;i++)for(int j=0;j<T;j++)for(int k=0;k<T;k++){
        double a=grids[0].z[i],b=grids[0].z[j],c=grids[0].z[k],d=1-a*a-b*b-c*c+2*a*b*c;
        if(!relaxed&&((a<.425)+(b<.425)+(c<.425)>1))continue;
        if(d<=0||d<2*.798*.798/(1-.798*.798)*(1-a)*(1-b)*(1-c)-relaxed*.03)continue;
        ix[0][ng]=i;ix[1][ng]=j;ix[2][ng]=k;
        th[0][ng]=atan2(sqrt(d),a-b*c);th[1][ng]=atan2(sqrt(d),b-a*c);th[2][ng]=atan2(sqrt(d),c-a*b);
        dih[0][ng]=(1+a-b-c)/sqrt(4*(1-b)*(1-c));dih[1][ng]=(1+b-c-a)/sqrt(4*(1-c)*(1-a));dih[2][ng]=(1+c-a-b)/sqrt(4*(1-a)*(1-b));
        ng++;
    }
    return L;
}
extern "C" double fit(const unsigned char* slots,const unsigned char* op,double*out,int seed,int a,int b,int c,double stop,double beta,double base,const double *extra){
    Model m;arr x;m.init(slots,op);m.stop=stop;m.base=base;m.extra=extra;
    mt19937 rng(seed);normal_distribution<double> z;
    double avg[]={.55,.44,.329,.207,.098,.049,.024,.016,.009,.006,.003,.001};
    double width[]={.062,.035,.038,.025,.009,.006,.004,.003,.002,.001,.001,.001};
    for(int l=0;l<K;l++)for(int k=sumr[l];k<sumr[l+1];k++)for(int i=k*N;i<(k+1)*N;i++){
      double s=k==sumr[l]?.024/avg[l]:1.;
      m.scale[i]=s;
      x[i]=(k==sumr[l]?avg[l]:z(rng)*width[l])/s;
    }
    for(int i=NF;i<L;i++){m.scale[i]=i<NF+N?beta:.05;x[i]=0;}
    if(!seed){
        for(int k=0;k<NF;k++)x[k]=out[k]/m.scale[k];
        for(int k=NF;k<NF0;k++)x[k]=out[k]/m.scale[k];
    }
    for(int i=NF0;i<L;i++){m.scale[i]=base;x[i]=sqrt(max(1.e-6,out[i])/base);}
    m.base=0.;
    for(auto&v:m.active)v.size=0;
    for(int stage=0;stage<3;stage++){
      int phase[3]={a,b,c};
      double smooth[]={.00046,.00012,.000032};
      double penalty[]={1.8,.85,.4};
      for(int pass=0;pass<phase[stage];pass++){
          m.mode=1;m.mu=smooth[stage];m.reg=0;
          arr tmp;m.eval(x,tmp);
          if(m.record<stop)break;
          m.anchor=x;m.reg=penalty[stage];
          m.mode=2;
          lbfgs(m,x,stage==0?42:65);
      }
    }
    arr tmp;m.mode=1;m.reg=0;m.eval(x,tmp);
    copy(m.best.begin(),m.best.end(),out);
    return -m.record;
}
