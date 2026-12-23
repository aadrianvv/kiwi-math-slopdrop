/* Independent exact integer finite spectral certificate search for the 55 specified
   source partitions. This is diagnostic C++, not a proof accepted by Lean. */
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
#include <chrono>
#include <cassert>
using I=mpz_class;
using U=uint64_t;
using namespace std;
struct KV { U k,q; bool operator==(const KV&a)const{return k==a.k&&q==a.q;} };
struct Hash { size_t operator()(const KV&z) const {
    U x=z.k+0x9e3779b97f4a7c15ull+(z.q<<6)+(z.q>>2); x^=z.q;
    x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;return x^(x>>31);
} };
static unsigned pc(U n){return popcount(n);}
U shape(const vector<int>&v) {
 U m=0; for(int i=0;i<(int)v.size();++i) if(v[i]) m|=1ull<<(v[i]+(int)v.size()-i-2);return m;
}
vector<int> rows(U b) {
 vector<int> v; int h=pc(b),i=0;
 while(b){int x=64-countl_zero(b);v.push_back(x-h+1+i++); b^=1ull<<(x-1);}return v;
}
template<class F> void strips(U b,int j,F fn) {
 U u=b;
 while(u) {
  int x=1+countr_zero(u);U ob=1ull<<(x-1); u^=ob; int y=x-j; if(y<0)continue;
  if(y&&(b&(1ull<<(y-1))))continue;
  U between=b&(ob-1)&~((1ull<<y)-1); U c=b^ob;
  if(y) c|=1ull<<(y-1);
  else {unsigned shift=1+countr_one(c);c=(shift>=64?0:c>>shift);}
  fn(c,(pc(between)&1)?-1:1);
 }
}
// A compact representation uses at most 5 limbs for any raw integer here.  The
// search retains no per-class heap allocations and checks exact tail norms only at
// reusable block boundaries; the ordering by a floating score never decides positivity.
struct Row {U q,w,f,t;double score;};
struct Mark {size_t at;I tail[2];};
struct Run {
 int n;U src;vector<I> fact;vector<Row> table; vector<U> pool; vector<Mark> marks;
 unordered_map<U,I> dims;unordered_map<KV,I,Hash> chars;
 I total[2]{}, pairings=0; uint64_t snodes=0,labels=0,uncovered=0,required=0,lcalls=0;
 struct Leading{I w; I h[2];}; vector<Leading> leading; uint64_t choose[65][9]{};
 size_t scale=0; int durfee=0; int maxPairs=0; size_t dimcap=230000,charcap=350000;
 U pack(const I& z) {
  bool neg=z<0;I v=neg?-z:z;if(mpz_sizeinbase(v.get_mpz_t(),2)<=61)return (mpz_get_ui(v.get_mpz_t())<<1)|(U)neg;
  size_t off=pool.size(),sz=mpz_size(v.get_mpz_t());assert(sz<32);pool.resize(off+sz); size_t cnt=0;
  mpz_export(pool.data()+off,&cnt,-1,sizeof(U),0,0,v.get_mpz_t());assert(cnt==sz);
  return (1ull<<63)|((U)off<<6)|((U)sz<<1)|(U)neg;
 }
 I unpack(U code) const {
  if(!(code>>63)) {I x((unsigned long)(code>>1));return (code&1)?-x:x;}
  I x;size_t off=(code&~(1ull<<63))>>6,sz=(code>>1)&31;
  mpz_import(x.get_mpz_t(),sz,-1,sizeof(U),0,0,pool.data()+off);return (code&1)?-x:x;
 }
 void values(const Row&r,I&w,I*h){w=unpack(r.w);I f=unpack(r.f),t=unpack(r.t);I u=f*f;h[0]=(u+t)/2;h[1]=(u-t)/2;}
 using Vec=unordered_map<U,I>;
 Run(vector<int>a) { for(int v:a)n0+=v; n=n0;src=shape(a);assert(rows(src)==a);fact.resize(n+1);fact[0]=1;for(int i=1;i<=n;++i)fact[i]=fact[i-1]*i;dims.emplace(0,1);for(int i=0;i<(int)a.size()&&a[i]>i;++i)durfee++;} int n0=0;
 I dim(U b) {
  auto it=dims.find(b);if(it!=dims.end())return it->second;
  auto v=rows(b);int s=0;I hooks=1;int h=v.size();
  for(int i=0;i<h;i++){s+=v[i];for(int c=0;c<v[i];++c){int j=i+1;while(j<h&&v[j]>c)++j; hooks*=v[i]-c+j-i-1;}}
  I d=fact[s]/hooks;if(dims.size()>dimcap)dims.clear();dims.emplace(b,d);return d;
 }
 Vec lower(const Vec&a,int j) {
  Vec out;for(auto&[b,v]:a)strips(b,j,[&](U c,int s){if(s>0)out[c]+=v;else out[c]-=v;});
  for(auto it=out.begin();it!=out.end();) {if(!it->second)it=out.erase(it);else ++it;}return out;
 }
 I linearDim(const Vec &v){I z=0;for(auto&[b,c]:v)z+=c*dim(b);return z;}
 // q stores successive prefix sizes (2 or more boxes per nontrivial part).
 void sourceDFS(U q,int size,int cap,int rep,const I &z0,const Vec&a,const Vec&b) {
  snodes++; I f=linearDim(a);I t=linearDim(b);I p=f*f+t, m=f*f-t; assert(p%2==0&&m%2==0);
  p/=2;m/=2;
  if(p||m) {
    I w=fact[n]/(fact[n-size]*z0);I w0=w*p*p,w1=w*m*m;
    total[0]+=w0;total[1]+=w1;I norm=w0+w1; table.push_back(Row{q,pack(w),pack(f),pack(t),norm.get_d()});
  }
  for(int j=min(cap,n-size);j>=2;--j) {
   auto a1=lower(a,j);Vec b1;
   if(j%2)b1=lower(b,j);else {auto tmp=lower(b,j/2);b1=lower(tmp,j/2);}
   if(a1.empty()&&b1.empty())continue;
   int rr=j==cap?rep+1:1;U qq=q|(1ull<<(size+j-1));
   sourceDFS(qq,size+j,j,rr,z0*j*rr,a1,b1);
  }
 }
 I ch(U b,U q) {
  if(!q)return dim(b);
  KV key{b,q};auto it=chars.find(key);if(it!=chars.end())return it->second;
  int j=1+countr_zero(q); U q0=(j>=64?0:q>>j);
  I ans=0; strips(b,j,[&](U c,int sg){I v=ch(c,q0);if(sg>0)ans+=v;else ans-=v;});
  if(chars.size()>charcap)chars.clear();chars.emplace(key,ans);return ans;
 }
 // The Bernstein creation formula s_(n-k,b) = sum (-1)^j h_(n-k+j)e_j^perp s_b
 // gives small-tail target characters as exact linear combinations of cycle-count binomials.
 struct PolyTerm {array<uint8_t,9> m{}; int coeff=0;};
 using Poly=vector<PolyTerm>;
 template<class F> void smallParts(int n,int mx,vector<int>&v,F&& emit) {
   if(!n){emit(v);return;}for(int i=min(n,mx);i>=1;--i){v.push_back(i);smallParts(n-i,i,v,emit);v.pop_back();}
 }
 U classcode(const vector<int>&p){int j=0;U q=0;for(int a:p)if(a>1){j+=a;q|=1ull<<(j-1);}return q;}
 Poly makePoly(const vector<int>&v) {
   if(v.empty())return {};vector<int>b(v.begin()+1,v.end());const int k=n-v.front();
   Poly P;vector<int>t,p;
   for(int a=0;a<=k;a++){
     vector<U> ss;
     smallParts(a,a,t,[&](const vector<int>&t) {
       if(t.size()>b.size())return;
       for(size_t i=0;i<b.size();i++){int d=b[i]-(i<t.size()?t[i]:0); if(d<0||d>1)return;}
       ss.push_back(shape(t));
     });
     smallParts(a,a,p,[&](const vector<int>&p){
       U q=classcode(p);I e=0;for(U f:ss)e+=ch(f,q);if((k-a)&1)e=-e;if(!e)return;
       PolyTerm r;for(int i:p)r.m[i]++;r.coeff=e.get_si(); P.push_back(r);
     });
   } return P;
 }
 I evalStable(const Poly&P,U q,int fixedpoints) {
   array<int,9> m{};m[1]=fixedpoints;
   while(q){int j=1+countr_zero(q);if(j<=8)m[j]++;q=(j>=64?0:q>>j);}
   int64_t ans=0;
   for(const auto&t:P){int64_t b=t.coeff; for(int j=1;j<=8 && b;j++)if(t.m[j])b*=(int64_t)choose[m[j]][t.m[j]];ans+=b;}
   return I((long)ans);
 }
 void label(const vector<int>&v) {
  labels++;int need=(v.size()==size_t(n)?(1<<(((n-durfee)/2)%2)):v.size()==1||(v.size()==2&&v[1]<=2)?1:3);
  required+=pc(need);
  vector<int> v0=v; bool dual=v.size()>(size_t)v.front();
  if(dual){v0.assign(v.front(),0);for(int a:v)for(int j=0;j<a;j++)v0[j]++;}
  U s=shape(v0); bool usePoly=(n-v0.front()<=8); Poly P;
  if(usePoly && v.size()!=1 && v.size()!=size_t(n) && !(v.size()==2 && v[1]<=2))P=makePoly(v0);I rem=fact[n],sum[2]{};
  int steps=0;
  unsigned mi=0;
  for(auto& row:table) {
    I w,h[2];if((size_t)steps<leading.size()){w=leading[steps].w;h[0]=leading[steps].h[0];h[1]=leading[steps].h[1];}
    else values(row,w,h);
    I y;int a=n-(row.q?64-countl_zero(row.q):0);
    if(v.size()==1)y=1;
    else if(v.size()==size_t(n)) {
      int moved=n-a; y=((moved-int(pc(row.q)))&1)?-1:1;
    } else if(v.size()==2&&v[1]==1)y=a-1;
    else if(v.size()==2&&v[1]==2) {
      U q=row.q;int c=0;while(q){int j=1+countr_zero(q);c+=j==2;q=(j>=64?0:q>>j);}
      y=a*(a-1)/2+c-a;
    } else {
      y=usePoly?evalStable(P,row.q,a):ch(s,row.q);if(dual&&((n-a-int(pc(row.q)))&1))y=-y;
      if(n<=14)assert(y==ch(shape(v),row.q));
    }
    I wy=w*y; rem-=wy*y; assert(rem>=0);steps++;
    for(int k=0;k<2;k++)if(need>>k &1)sum[k]+=wy*h[k];
    if(marks[mi].at==(size_t)steps){
      for(int k=0;k<2;k++)if((need>>k&1)&&sum[k]>0&&sum[k]*sum[k]>rem*marks[mi].tail[k])need^=1<<k;
      mi++;
    }
    if(!need)break;
  }
  if(need){if(uncovered<2){cerr<<"uncovered ";for(auto a:v)cerr<<a<<",";cerr<<" signs "<<need<<"\n";}uncovered+=pc(need);}
  pairings+=steps;maxPairs=max(maxPairs,steps);if(labels%200000==0 || (n>=50 && (labels==50||labels==200||labels==2000||labels==20000)))cerr<<"labels "<<labels<<" pairings "<<pairings<<"\n";
 }
 void enumP(int rem,int cap,vector<int>&v) {if(!rem){label(v);return;}for(int i=min(rem,cap);i>=1;--i){v.push_back(i);enumP(rem-i,i,v);v.pop_back();}}
 void run() {
   for(int i=0;i<=n;i++){choose[i][0]=1;for(int j=1;j<=min(8,i);j++)choose[i][j]=(i?choose[i-1][j-1]+choose[i-1][j]:0);}
   Vec init;init.emplace(src,1);table.reserve(n==64?1300000:0);pool.reserve(n==64?8000000:0);sourceDFS(0,0,n,0,I(1),init,init);cerr<<"source n="<<n<<" classes="<<table.size()<<" nodes="<<snodes<<"\n";
   sort(table.begin(),table.end(),[](auto&a,auto&b){if(a.score!=b.score)return a.score>b.score;return a.q<b.q;});
   I t[2]{total[0],total[1]};size_t j=0;
   for(auto&row:table){++j;I w,h[2];values(row,w,h);if(j<=8192)leading.push_back(Leading{w,{h[0],h[1]}});for(int k=0;k<2;k++)t[k]-=w*h[k]*h[k];
     if(j<=256||j%16==0||j==table.size())marks.push_back(Mark{j,{t[0],t[1]}});
   }
   assert(t[0]==0&&t[1]==0);
   vector<int> v;enumP(n,n,v);cout<<"n="<<n<<" p="<<labels<<" required="<<required<<" missing="<<uncovered<<" sourceNodes="<<snodes<<" mergedClassCount="<<table.size()<<" pairings="<<pairings<<" maxPrefix="<<maxPairs<<" energy+="<<total[0]<<" energy-="<<total[1]<<"\n";
 }
};
int main(int argc,char**argv){for(int i=1;i<argc;i++){stringstream ss(argv[i]);string z;vector<int> v;while(getline(ss,z,','))v.push_back(stoi(z));Run r(v);assert(r.n>=10&&r.n<=64);r.run();cout.flush();if(r.uncovered)return 1;} }
