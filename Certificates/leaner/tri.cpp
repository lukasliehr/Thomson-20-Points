// Start with the octahedron. Undo contractions of edges on no induced square.
#include <algorithm>
#include <array>
#ifdef NDEBUG
#error Assertions are required
#endif
#include <bit>
#include <iostream>
#include <vector>
#include <cstdlib>
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <cassert>
#include <unordered_set>
#include <unordered_map>
#include <chrono>
#include <string>
using namespace std;
using U=uint32_t;
using Wide=uint64_t;
struct Graph {
  U a[20]={};
  void add(int i,int j){a[i]|=1u<<j;a[j]|=1u<<i;}
  void del(int i,int j){a[i]^=1u<<j;a[j]^=1u<<i;}
  int degree(int i)const{return popcount(a[i]);}
  bool edge(int i,int j)const{return a[i]>>j&1;}
};
#define EACH(i,m) for(U mask_##i=(m),i=0;mask_##i && (i=countr_zero(mask_##i),true);mask_##i&=mask_##i-1)
constexpr U bit(int i){return 1u<<i;}
#ifndef CHECKER
using Label=array<U,20>;
struct Hash{size_t operator()(const Label& L)const{Wide r=0;for(U x:L)r=r*UINT64_C(0x9E3779B97F4A7C15)+x;return r;}};
// Use the faces to select a labelling. Any relabelling works for coverage.
// Return the labelled adjacency matrix itself, not only a fingerprint.
Label key(const Graph& g,int n) {
  Wide best=UINT64_MAX;U verts=0;
  for(int i=0;i<n;++i) {
    Wide score=0;
    EACH(j,g.a[i])score+=UINT64_C(1)<<(4*(g.degree(j)-4));
    score|=Wide(20-g.degree(i))<<58;
    if(score<best){best=score;verts=0;}
    if(score==best)verts|=bit(i);
  }
  Label top={};top[0]=0xffffffffu;
  EACH(x,verts){
    // Find a rare dart type at the root and try all ties, with both orientations.
    int bestDegree=0;U starts=0;
    EACH(y,g.a[x]){
      int d=g.degree(y);
      if(d>bestDegree){bestDegree=d;starts=0;}
      if(d==bestDegree)starts|=bit(y);
    }
    EACH(y,starts)EACH(z,g.a[x]&g.a[y]){
      U seen=0,index[20];int order[20],m=0;
      auto put=[&](int i){assert(i>=0&&i<n&&m<n&&!(seen&bit(i)));index[i]=bit(m);order[m++]=i;seen|=bit(i);};
      put(x);put(y);put(z);
      // At the root orient y toward z. At any other vertex orient from
      // the lowest-index neighbour to the lowest-index common neighbour
      // already seen; the full link of its BFS parent has been traversed.
      for(int q=0;q<m;++q){
        int i=order[q];
        if(!(g.a[i]&~seen))continue;
        int j=y,k=z;
        if(q){
          int r=0;while(r<m&&!g.edge(i,order[r]))r++;assert(r<m);
          j=order[r];
          int s=0;while(s<m&&!(g.a[i]&g.a[j]&bit(order[s])))s++;assert(s<m);
          k=order[s];
        }
        int start=j;
        do {
          U b=(g.a[i]&g.a[k])&~bit(j);
          assert(has_single_bit(b));j=k;k=countr_zero(b);
          if(!(seen&bit(k)))put(k);
        }while(k!=start);
      }
      assert(m==n&&seen==bit(n)-1);Label code={};
      for(int i=0;i<n;i++)EACH(j,g.a[order[i]])code[i]|=index[j];
      if(code<top)top=code;
    }
  }
  assert(top[0]!=0xffffffffu);
  return top;
}
#include "reach.h"
int main(){
  reach();
  Graph oct;
  for(int i=0;i<6;i++)for(int j=0;j<i;j++)if(i/2!=j/2)oct.add(i,j);
  vector<Graph> layer{ oct };
  for(int n=6;n<20;n++){
    unordered_set<Label,Hash> seen;
    vector<Graph> next; if(n>=17){next.reserve(n==19?34000:800000);seen.reserve(next.capacity());}
    size_t splits=0;
    for(auto g:layer){
      Hist parent=0;for(int u=0;u<n;u++)parent+=D(g.degree(u));
      assert(allowed[n].count(parent));
      for(int i=0;i<n;i++){
        int ring[20],d=g.degree(i);ring[0]=countr_zero(g.a[i]);ring[1]=countr_zero(g.a[ring[0]]&g.a[i]);
        for(int r=2;r<d;r++){
          U z=g.a[i]&g.a[ring[r-1]]&~bit(ring[r-2]);assert(has_single_bit(z));ring[r]=countr_zero(z);
        }
        for(int s=0;s<d;s++)for(int r=s+2;r<d;r++){
          if(!s&&r==d-1)continue;
          int x=g.degree(ring[s]),y=g.degree(ring[r]);
          Hist child=parent-D(d)-D(x)-D(y)+D(x+1)+D(y+1)+D(2+r-s)+D(d+2-r+s);
          if(!allowed[n+1].count(child))continue;
          Graph h=g;h.add(i,n);h.add(n,ring[s]);h.add(n,ring[r]);
          for(int u=s+1;u<r;u++){h.del(i,ring[u]);h.add(n,ring[u]);}
          if(n==19){
            bool stop=false;
            for(int j=0;j<=n;j++){
              int D=h.degree(j);
              if(D>7){stop=true;break;}
            }
            if(stop)continue;
          }
          ++splits;
          if(seen.emplace(key(h,n+1)).second)next.push_back(h);
        }
      }
    }
    layer.swap(next);cout<<n+1<<" splits "<<splits<<" kept "<<layer.size()<<endl;
  }
  size_t stats[9][21]={};
  for(auto&g:layer){int mx=0,n4=0;for(int i=0;i<20;i++){mx=max(mx,g.degree(i));n4+=g.degree(i)==4;}assert(mx<=8);stats[mx][n4]++;}
  for(int i=6;i<=8;i++){size_t total=0;cout<<"max "<<i<<" by n4:";for(auto a:stats[i]){total+=a;cout<<" "<<a;}cout<<" total "<<total<<endl;}
  FILE* f=fopen("tri20.bin","wb");assert(f);
  assert(fwrite(layer.data(),sizeof(Graph),layer.size(),f)==layer.size());assert(!fclose(f));
  return 0;
}
#endif
