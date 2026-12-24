# Independent exact A replay, grade 1201

16 Dec 2026. A separate C++ construction verified the grade-1201 A certificate with base support counts 43,41,33,31,32,38,35. Binary column elimination found rank 6244249 of 6244259 rows and 6801445 columns. All 1201 grades passed except 375,683,684,685,991,992,993,994,995. Each misses one row except grade 993 misses two. A separate maximum matching run with all eligible support monomials (no coefficient sampling) found exactly the same nine shortages, proving the unperturbed grading could not suffice.

Independent augmented row elimination and quotient reduction verified the same single shift +459 with perturbation supports 21,17,23,23,21,18,21. All ten missing dimensions have independent images in the dual Schur map. Total binary full rank of the pencil over F₂(λ) is 6244259. For different target grades g the source grades g−459 mod 1201 are different, so these independent gains do not double count. Base source SHA256 75893a6a39c84d70436a8b99785c0b8d3a70222f80a881adc4e989ce8f7e73f2; shift source SHA256 b96b2d15d9a3d4cd3d1423429efb6d3d8ffd08a717d82d4a5323a3685742eb93, with newline convention from here-doc. Compiled with g++ -O3 -march=native -Wall -Wextra.

## Base replay

```cpp
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using u=uint32_t; using V=vector<u>;
const uint32_t mask=127; const int H=1<<28;
template<class F> void list(int d,F f){for(int a=0;a<=d;a++) for(int b=0;b<=d-a;b++)for(int c=0;c<=d-a-b;c++)for(int e=0;e<=d-a-b-c;e++)f(a,b,c,e);}
u pk(int a,int b,int c,int d){return a+(b<<7)+(c<<14)+(d<<21);}
int rank2(const vector<V>& cols,int n){
 const int w=(n+63)/64; vector<uint64_t> piv(size_t(n)*w), row(w);int rank=0;
 for(const V& col:cols){fill(row.begin(),row.end(),0);for(u i:col){assert(i<(u)n);row[i/64]^=uint64_t(1)<<(i%64);}
  for(int j=w-1;j>=0;){if(!row[j]){--j;continue;}int bit=64*j+63-__builtin_clzll(row[j]);uint64_t *p=&piv[size_t(bit)*w];if(!p[j]){copy(row.begin(),row.begin()+j+1,p);if(++rank==n)return n;break;}
   for(int k=0;k<=j;k++)row[k]^=p[k];}
 }return rank;
}

int main() {
 const int mod=1201, D=109; vector<V> dom(mod); vector<uint32_t> base(D*D*D,0);
 vector<uint16_t> loc(6800000,65535); vector<int> cod(mod);
 auto grade=[](int a,int b,int c,int d){return (a+2*b+310*c+1144*d)%1201;};
 loc.resize(6500000);
 // Coordinates equal to 109 occur only on four extreme monomials. Use 110 as the radix.
 base.resize(110*110*110);
 auto index=[](int a,int b,int c){return (a*110+b)*110+c;};
 u count=0;
 list(109,[&](int a,int b,int c,int d){if(d==0)base[index(a,b,c)]=count;if(max({a,b,c,d})>=21)loc[count]=cod[grade(a,b,c,d)]++;else loc[count]=65535;count++;});
 list(67,[&](int a,int b,int c,int d){dom[grade(a,b,c,d)].push_back(pk(a,b,c,d));});
 int grades[]={21,42,84,310*21%mod,620*21%mod,1144*21%mod,2288*21%mod};
 uint32_t s=63841; V f[7];
 for(int i=0;i<7;i++){
  for(int c=0;c<=42;c++)for(int d=0;d<=42-c;d++)for(int b=0;b<=42-c-d;b++){
   int a=((grades[i]-310*c-1144*d-2*b)%mod+mod)%mod, e=42-c-d-b-a;
   if(e<0||max({a,b,c,d})<21)continue;
   s=s*1664525u+1013904223u;
   if(s<3u*(1u<<30)||((e==0||e==21)&&max({a,b,c,d,e})==42-e))f[i].push_back(pk(a,b,c,d));
  }
  cout<<f[i].size()<<" ";
 }
 cout<<endl;
 long long rr=0,rank=0,cc=0; int failures=0;
 for(int g=0;g<mod;g++){
  vector<V> z;
  for(int i=0;i<7;i++)for(u p:dom[(g+mod-grades[i])%mod]){
   V v;v.reserve(f[i].size());
   for(u q:f[i]){u k=p+q;int a=k&127,b=(k>>7)&127,c=(k>>14)&127,d=(k>>21)&127;
    auto row=loc[base[index(a,b,c)]+d];assert(row<cod[g]);v.push_back(row);}
   z.push_back(move(v));}
  int r=rank2(z,cod[g]);rank+=r;rr+=cod[g];cc+=z.size();if(r!=cod[g]){failures++;cout<<"deficiency "<<g<<" "<<cod[g]-r<<endl;}
  if(g%100==99)cerr<<"completed "<<g+1<<endl;
 }
 cout<<"A rows "<<rank<<"/"<<rr<<"; columns "<<cc<<"; failures "<<failures<<endl;
}

```

## Single-shift replay

```cpp
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using u=uint32_t; using V=vector<u>;
const uint32_t mask=127; const int H=1<<28;
template<class F> void list(int d,F f){for(int a=0;a<=d;a++) for(int b=0;b<=d-a;b++)for(int c=0;c<=d-a-b;c++)for(int e=0;e<=d-a-b-c;e++)f(a,b,c,e);}
u pk(int a,int b,int c,int d){return a+(b<<7)+(c<<14)+(d<<21);}
int rank2(const vector<V>& cols,int n){
 const int w=(n+63)/64; vector<uint64_t> piv(size_t(n)*w), row(w);int rank=0;
 for(const V& col:cols){fill(row.begin(),row.end(),0);for(u i:col){assert(i<(u)n);row[i/64]^=uint64_t(1)<<(i%64);}
  for(int j=w-1;j>=0;){if(!row[j]){--j;continue;}int bit=64*j+63-__builtin_clzll(row[j]);uint64_t *p=&piv[size_t(bit)*w];if(!p[j]){copy(row.begin(),row.begin()+j+1,p);if(++rank==n)return n;break;}
   for(int k=0;k<=j;k++)row[k]^=p[k];}
 }return rank;
}

int main() {
 const int mod=1201, D=109; vector<V> dom(mod); vector<uint32_t> base(D*D*D,0);
 vector<uint16_t> loc(6800000,65535); vector<int> cod(mod);
 auto grade=[](int a,int b,int c,int d){return (a+2*b+310*c+1144*d)%1201;};
 loc.resize(6500000);
 // Coordinates equal to 109 occur only on four extreme monomials. Use 110 as the radix.
 base.resize(110*110*110);
 auto index=[](int a,int b,int c){return (a*110+b)*110+c;};
 u count=0;
 list(109,[&](int a,int b,int c,int d){if(d==0)base[index(a,b,c)]=count;if(max({a,b,c,d})>=21)loc[count]=cod[grade(a,b,c,d)]++;else loc[count]=65535;count++;});
 list(67,[&](int a,int b,int c,int d){dom[grade(a,b,c,d)].push_back(pk(a,b,c,d));});
 int grades[]={21,42,84,310*21%mod,620*21%mod,1144*21%mod,2288*21%mod};
 uint32_t s=63841; V f[7];
 for(int i=0;i<7;i++){
  for(int c=0;c<=42;c++)for(int d=0;d<=42-c;d++)for(int b=0;b<=42-c-d;b++){
   int a=((grades[i]-310*c-1144*d-2*b)%mod+mod)%mod, e=42-c-d-b-a;
   if(e<0||max({a,b,c,d})<21)continue;
   s=s*1664525u+1013904223u;
   if(s<3u*(1u<<30)||((e==0||e==21)&&max({a,b,c,d,e})==42-e))f[i].push_back(pk(a,b,c,d));
  }
  cout<<f[i].size()<<" ";
 }
 cout<<endl;

 const int shift=459; V perturb[7]; s=63841;
 for(int i=0;i<7;i++){
  for(int c=0;c<=42;c++)for(int d=0;d<=42-c;d++)for(int b=0;b<=42-c-d;b++){
   int a=((grades[i]+shift-310*c-1144*d-2*b)%mod+mod)%mod, e=42-c-d-b-a;
   if(e<0||max({a,b,c,d})<21)continue;
   s=s*1664525u+1013904223u;
   if(s>>31)perturb[i].push_back(pk(a,b,c,d));
  }
  cout<<perturb[i].size()<<" ";
 }
 cout<<endl;
 auto matrix=[&](int source, int out, const V* forms){
  vector<V> z;
  for(int i=0;i<7;i++)for(u p:dom[(source+mod-grades[i])%mod]){
   V v;v.reserve(forms[i].size());
   for(u q:forms[i]){u k=p+q;int a=k&127,b=(k>>7)&127,c=(k>>14)&127,d=(k>>21)&127;
    auto row=loc[base[index(a,b,c)]+d];assert(row<cod[out]);v.push_back(row);}
   z.push_back(move(v));}
  return z;
 };
 using W=vector<uint64_t>;
 auto build=[](const vector<V>& cols, int n, bool aug){
  int w=(cols.size()+63)/64, extra=aug?(n+63)/64:0;
  vector<W> row(n,W(w+extra));
  for(int j=0;j<(int)cols.size();j++)for(u i:cols[j])row[i][j/64]^=uint64_t(1)<<(j%64);
  if(aug)for(int i=0;i<n;i++)row[i][w+i/64]=uint64_t(1)<<(i%64);
  return row;
 };
 auto reduce=[](W& row,const vector<W>& piv,int w){
  for(int j=w-1;j>=0;){if(!row[j]){--j;continue;}
   int p=64*j+63-__builtin_clzll(row[j]); if(piv[p].empty())return p;
   for(int k=0;k<(int)row.size();k++)row[k]^=piv[p][k];
  }return -1;
 };
 const int targets[]={375,683,684,685,991,992,993,994,995};
 int total=0;
 for(int g:targets){
  auto M=matrix(g,g,f); int width=(M.size()+63)/64;
  auto rows=build(M,cod[g],true); vector<W> pivot(M.size()), nulls;
  for(W& v:rows){int col=reduce(v,pivot,width);
   if(col>=0)pivot[col]=move(v);else nulls.emplace_back(v.begin()+width,v.end());}
  int src=(g-shift+mod)%mod;
  auto Ns=matrix(src,src,f), U=matrix(src,g,perturb);
  assert(Ns.size()==U.size());width=(Ns.size()+63)/64;
  vector<W> piv(Ns.size());
  for(W& v:build(Ns,cod[src],false)){int col=reduce(v,piv,width);if(col>=0)piv[col]=move(v);}
  int gain=0;
  for(const W& ell:nulls){
   W v(width);
   for(int i=0;i<(int)U.size();i++){bool on=false;for(u j:U[i])on^=(ell[j/64]>>(j%64))&1;
    if(on)v[i/64]^=uint64_t(1)<<(i%64);}
   int col=reduce(v,piv,width);if(col>=0){gain++;piv[col]=move(v);}
  }
  total+=gain;
  cout<<"grade "<<g<<" residual "<<nulls.size()<<" restored "<<gain<<endl;
 }
 cout<<"restored total "<<total<<endl;
}

```
