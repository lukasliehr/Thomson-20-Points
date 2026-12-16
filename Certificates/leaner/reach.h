// Degree multiset reachability. Five bits suffice for any one count.
using Hist=__uint128_t;
struct HHash {size_t operator()(Hist h)const{return (uint64_t(h)*UINT64_C(0x9E3779B97F4A7C15))^uint64_t(h>>64);}};
static unordered_set<Hist,HHash> allowed[21];
static Hist D(int d){assert(d>=4&&d<=19);return Hist(1)<<(5*(d-4));}
static int countd(Hist h,int d){return int((h/D(d))&31);}
static void reach(){
    for(int four=0;four<=5;four++)for(int seven=0;seven<=5-four;seven++){
        int six=8+four-2*seven,five=20-four-seven-six;
        if(six<0||five<0)continue;
        assert(4*four+5*five+6*six+7*seven==108);
        allowed[20].insert(D(4)*four+D(5)*five+D(6)*six+D(7)*seven);
    }
    for(int n=20;n>6;n--)for(Hist h:allowed[n]){
        // In the child choose the endpoints of the contracting edge,
        // followed by the two distinct other vertices that lose a neighbour.
        for(int x=4;x<n;x++)if(countd(h,x)){
            Hist a=h-D(x);
            for(int y=x;y<n;y++)if(countd(a,y)&&x+y-4<n-1){
                Hist b=a-D(y);
                for(int s=5;s<n;s++)if(countd(b,s)){
                    Hist c=b-D(s);
                    for(int t=s;t<n;t++)if(countd(c,t)){
                        Hist r=c-D(t)+D(s-1)+D(t-1)+D(x+y-4);
                        bool possible=true;
                        for(int j=n-1;j<n;j++)if(countd(r,j))possible=false;
                        if(possible)allowed[n-1].insert(r);
                    }
                }
            }
        }
    }
    assert(allowed[6].count(6*D(4)));
    for(int i=6;i<=20;i++)cout<<i<<" histograms "<<allowed[i].size()<<endl;
}
