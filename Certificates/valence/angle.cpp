// Adapted from reductions/ref/bern.cpp. The third tensor majorizes the
// cosine of the angle. A concave lower bound is applied to control values.
#include <cstdint>
#include <vector>
#include <memory>
#include <array>
#include <iostream>
#include <cstdlib>
#include <algorithm>
#include <cassert>
#ifdef NDEBUG
#error Enable assertions
#endif
using I=int64_t;
using Wide=__int128;
constexpr int n=25,N=n*n*n;
using Tensor=std::array<I,N>;
struct Box {Tensor p,d,c;};
I loss=0,nodes=0,coef;
constexpr int maxdepth=42;
constexpr I sc=I(1)<<40;
std::vector<std::unique_ptr<Box>> work;
std::vector<I> table;
I theta(I c) {
    // Output in units 1/10000 radians. The caller guarantees c<=sc.
    if(c<=0)return 15707+std::min<I>(20000,(-c*Wide(10000))/sc);
    return std::upper_bound(table.begin(),table.end(),-c)-table.begin()-1;
}
bool positive(const Box &b) {
    if(*std::max_element(b.d.begin(),b.d.end())<0)return true;
    if(*std::min_element(b.p.begin(),b.p.end())+loss>=0)return true;
    bool regular=*std::max_element(b.c.begin(),b.c.end())<=sc;
    auto slack=[&](int i)->I{
        return b.p[i]+loss+(regular?I(Wide(coef)*theta(b.c[i])/10000):0);
    };
    I u=0,v=1;
    for(int i=0;i<N;i++){
        I a=slack(i);
        if(a>=0)continue;
        I d=b.d[i];
        if(d>=0)return false;
        if(Wide(a)*v<Wide(d)*u){u=-a;v=-d;}
    }
    if(!u)return true;
    for(int i=0;i<N;i++)
        if(b.d[i]>0 && Wide(slack(i))*v < Wide(u)*b.d[i])return false;
    return true;
}
template<int up> void split(const Tensor &x, Tensor &l, Tensor &r, int s) {
    for(int base=0;base<N;base+=n*s){
        for(int i=0;i<s;i++){
            int b=base+i;
            I t[n];
            for(int j=0;j<n;j++)t[j]=x[b+j*s];
            l[b]=t[0];r[b+(n-1)*s]=t[n-1];
            for(int k=1;k<n;k++){
                for(int j=0;j<n-k;j++)t[j]=(t[j]+t[j+1]+up)>>1;
                l[b+k*s]=t[0];r[b+(n-1-k)*s]=t[n-1-k];
            }
        }
    }
}
void check(const Box &b,int depth) {
    ++nodes;
    if(positive(b))return;
    if(depth==maxdepth) {
        // Find a smaller safe correction than the worst (possibly infeasible)
        // corner. The upper endpoint always has a proof.
        I lo=loss,hi=std::max(loss,-*std::min_element(b.p.begin(),b.p.end()));
        while(hi-lo>16384) {
            loss=lo+(hi-lo)/2;
            if(positive(b))hi=loss;
            else lo=loss;
        }
        loss=hi;
        return;
    }
    Box &left=*work[2*depth],&right=*work[2*depth+1];
    // Choose a coordinate. This choice has no bearing on the proof.
    int axis=depth%3;
    int stride=axis==0?n*n:axis==1?n:1;
    split<0>(b.p,left.p,right.p,stride);
    split<1>(b.d,left.d,right.d,stride);
    split<1>(b.c,left.c,right.c,stride);
    check(left,depth+1);check(right,depth+1);
}
int main(){
    std::ios::sync_with_stdio(false);
    Box original;
    if(!(std::cin>>coef) || coef<0 || coef>(I(1)<<54))return 2;
    table.resize(15708);
    for(I&v:table)if(!(std::cin>>v)||v< -sc||v>0)return 3;
    if(table[0]!=-sc || !std::is_sorted(table.begin(),table.end()))return 4;
    for(Tensor* t:{&original.p,&original.d,&original.c})for(I&v:*t)
        if(!(std::cin>>v)||v<-(I(1)<<60)||v>(I(1)<<60))return 5;
    for(int i=0;i<2*maxdepth;i++)work.emplace_back(new Box);
    check(original,0);
    std::cout<<loss<<" "<<nodes<<"\n";
}
