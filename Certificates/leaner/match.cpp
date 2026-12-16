// Confirm a full, relabelled adjacency match for each surviving triangulation.
// The proposing census may have been produced by any means.
#define main generate_triangulations
#include "tri.cpp"
#undef main
int main(int argc,char**argv){
  assert(argc==3);
  unordered_set<Label,Hash> seen;
  seen.reserve(35000);
  Graph g;
  size_t cnt=0, matched=0;
  for(int s=0;s<2;s++){
    FILE*f=fopen(argv[s+1],"rb");assert(f);
    for(;;){
      auto nr=fread(&g,1,sizeof(g),f);
      if(!nr)break;
      assert(nr==sizeof(g));
      int mx=0,ds=0;
      for(int i=0;i<20;i++){
        assert(!(g.a[i]>>20)&&!g.edge(i,i));
        assert(g.degree(i)>=4&&g.degree(i)<=8);
        mx=max(mx,g.degree(i));ds+=g.degree(i);
        EACH(j,g.a[i])assert(g.edge(j,i));
      }
      assert(ds==108);
      int v=0;for(int i=0;i<20;i++)v+=g.degree(i)==4||g.degree(i)==7;assert(mx<=7&&v<=5);
      Label q=key(g,20);
      if(s==0){++cnt;assert(seen.insert(q).second);}
      else{++matched;assert(seen.erase(q)==1);}
    }
    assert(feof(f)&&!ferror(f));assert(!fclose(f));
  }
  assert(cnt==33493 && matched==cnt && seen.empty());
  cout<<"PASS full adjacency matrices matched for "<<cnt<<" triangulations of maximum degree at most seven"<<endl;
}
