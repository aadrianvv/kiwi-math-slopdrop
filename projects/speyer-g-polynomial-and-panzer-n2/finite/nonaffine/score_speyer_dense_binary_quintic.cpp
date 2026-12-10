// Exact Ferroni coefficient g_5 for simple binary rank-seven matroids up to 127 points.
// No circuit enumeration or per-word table: cyclic flats and path DP by rank/size chain.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <limits>
#include <sstream>
#include <unordered_map>
#include <vector>
using U=uint64_t;
struct B {
 U a=0,b=0;
 bool operator==(const B& q)const{return a==q.a&&b==q.b;}
};
struct Hash{size_t operator()(B x) const{return x.a^(x.b*0x9E3779B97F4A7C15ULL);}};
void set(B& b,int i){if(i<64)b.a|=U(1)<<i;else b.b|=U(1)<<(i-64);}
bool has(B x,int i){return (i<64)?(x.a>>i&1):(x.b>>(i-64)&1);}
bool sub(B x,B y){return (x.a&~y.a)==0&&(x.b&~y.b)==0;}
int pc(B x,B y){return __builtin_popcountll(x.a&y.a)+__builtin_popcountll(x.b&y.b);}
void iter(B z,const std::function<void(int)>& f){
 for(U a=z.a;a;a&=a-1)f(__builtin_ctzll(a));
 for(U b=z.b;b;b&=b-1)f(64+__builtin_ctzll(b));
}
struct Geometry{
 struct Sub{B a;int r;std::vector<int> down,up;};
 std::vector<Sub> all;
 Geometry(){
  B z;set(z,0); all.push_back({z,0,{}, {}});
  std::unordered_map<B,int,Hash> I{{z,0}};
  for(int j=0;j<int(all.size());j++){
   B W=all[j].a;int r=all[j].r;
   if(r==6)continue;
   std::vector<int>A;
   for(int x=1;x<128;x++)if(!has(W,x)){
    B V=W;iter(W,[&](int w){set(V,w^x);});
    auto [it,ok]=I.emplace(V,all.size());
    if(ok)all.push_back({V,r+1,{}, {}});
    A.push_back(it->second);
   }
   std::sort(A.begin(),A.end());A.erase(std::unique(A.begin(),A.end()),A.end());
   for(int a:A)all[a].down.push_back(j);
  }
  assert(all.size()==29211);
  for(int j=1;j<(int)all.size();j++) for(int b:all[j].down)if(all[b].r>=2)all[b].up.push_back(j);
  for(int j=all.size()-1;j>=0;j--)if(all[j].r>=2){
     auto& a=all[j].up;
     int k=a.size();
     for(int s=0;s<k;s++){
       const auto& b=all[a[s]].up;
       a.insert(a.end(),b.begin(),b.end());
     }
     std::sort(a.begin(),a.end());a.erase(std::unique(a.begin(),a.end()),a.end());
  }
 }
};
struct Score{
 Geometry const &g;
 int n,H,V,D;
 std::unordered_map<U,int64_t> cache;
 std::vector<int> count;
 std::vector<unsigned char> live;
 std::unordered_map<U,int64_t> subcache;
 Score(Geometry const& x,int nn,int i):g(x),n(nn),H(nn-7-i),V(7-i),D(i-1),count(x.all.size()),live(x.all.size()){}
 int64_t ways(U chain){
   auto p=cache.find(chain);
   if(p!=cache.end())return p->second;
   int req[128]{};
   for(U q=chain;q;q>>=10){int j=q&1023;req[(j>>3)-1]=2*(j&7);}
   int64_t v[128][7][7]{};
   v[0][0][0]=1;
   for(int h=0;h<=H;h++)for(int k=0;k<=V;k++)for(int d=0;d<=D;d++)if(v[h][k][d]){
      int x=h+k+2*d,y=2+2*(k+d);
      int64_t w=v[h][k][d];
      if(h<H&&y>req[x+1]) v[h+1][k][d]+=w;
      if(k<V&&y+2>req[x+1])v[h][k+1][d]+=w;
      if(d<D&&y+1>req[x+1]&&y+2>req[x+2])v[h][k][d+1]+=w;
   }
   auto w=v[H][V][D];cache.emplace(chain,w);return w;
 }
 int64_t go(int j,U chain){
   const U key=(chain<<15)|j;
   auto f=subcache.find(key);
   if(f!=subcache.end())return f->second;
   int64_t v=ways(chain);
   for(int k:g.all[j].up)if(live[k]){
      U nkey=(chain<<10)|(8*count[k]+g.all[k].r);
      if(ways(nkey))v-=go(k,nkey);
   }
   subcache.emplace(key,v);
   return v;
 }
 int64_t get(const std::vector<int>& a){
   B p;for(int x:a){assert(x>0&&x<128&&!has(p,x));set(p,x);}
   std::vector<int> F;
   std::fill(live.begin(),live.end(),0); subcache.clear();
   for(int j=0;j<int(g.all.size());j++){
     const auto&A=g.all[j];int k=count[j]=pc(A.a,p);
     if(k<=A.r||k==n)continue;
     // No hyperplane of the flat may contain all but one of its points.
     bool cyclic=true;
     for(int d:A.down)if(k-count[d]<2){cyclic=false;break;}
     if(cyclic){F.push_back(j);live[j]=1;}
   }
   int64_t val=ways(0);
   for(int j:F){const U c=8*count[j]+g.all[j].r;if(ways(c))val-=go(j,c);}
   return val;
 }
};
int main(int argc,char**argv){
 assert(argc>=3);int n=std::atoi(argv[1]);assert(n>7&&n<=64);
 int k=argc>=4?std::atoi(argv[3]):5;assert(k>=1&&k<=7&&k<=n-7);
 Geometry G;Score s(G,n,k);std::ifstream f(argv[2]);assert(f.good());
 int ct=0,neg=0;int64_t mi=std::numeric_limits<int64_t>::max(),mx=-mi;
 for(std::string l;std::getline(f,l);){
   std::istringstream xx(l);std::vector<int>a;for(int x;xx>>x;)a.push_back(x);
   if(a.empty())continue;assert((int)a.size()==n);ct++;int64_t y=s.get(a);
   mi=std::min(mi,y);mx=std::max(mx,y);if(y<0){neg++;std::cout<<l<<" "<<y<<"\n";}
 }
 std::cerr<<n<<" g_"<<k<<" checked "<<ct<<" negatives "<<neg<<" min "<<mi<<" max "<<mx<<"\n";
 return neg?1:0;
}
