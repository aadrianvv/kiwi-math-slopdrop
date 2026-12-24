# Independent exact replay: Fröberg B and C

16 Dec 2026 22:20 UTC. A separately implemented C++ replay reconstructed the two certificates from froberg-ci-bc.md and tested them over F₂. It used independent column-major binary elimination with custom word-packed pivots. It checked the predicted Koszul-adjusted rank per B block, and exact injection per C block.

- B: 923433 / 1049118 columns, 1059869 rows, all 521 block assertions passed.
- C: 1064532 / 1064532 columns, 1083944 rows, all 529 block assertions passed.
- Source SHA256 d5615a3d1721b3bcd4f08c1bcdd8c2e978a167b93c5c6bc0adc661516beae82c (including one trailing blank line).
- Built and run with `g++ -O3 -march=native -Wall -Wextra replay.cpp -o replay; ./replay C; ./replay B`.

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
  for(int j=w-1;j>=0;){if(!row[j]){--j;continue;}int bit=64*j+63-__builtin_clzll(row[j]);uint64_t *p=&piv[size_t(bit)*w];if(!p[j]){copy(row.begin(),row.begin()+j+1,p);++rank;break;}
   for(int k=0;k<=j;k++)row[k]^=p[k];}
 }return rank;
}
void B(){
 const int m=521; vector<V> dom(m),cod(m),kos(m);vector<int> loc(H,-1);
 auto g=[](int a,int b,int c,int d){ return (a+2*b+100*c+236*d)%521; };
 list(43,[&](int a,int b,int c,int d){if(max({a,b,c,d})>=13)dom[g(a,b,c,d)].push_back(pk(a,b,c,d));});
 list(69,[&](int a,int b,int c,int d){if(max({a,b,c,d})>=13){auto &v=cod[g(a,b,c,d)];loc[pk(a,b,c,d)]=int(v.size());v.push_back(pk(a,b,c,d));}});
 list(17,[&](int a,int b,int c,int d){kos[g(a,b,c,d)].push_back(pk(a,b,c,d));});
 const int c[]={13,26,52,1300%521,2600%521,3068%521,6136%521};
 const vector<V> f={{13,31474944,33619973,83592,83970,84096,2228621},{26,152,278,404,530,1664,8405394,8405520,27361537,2230146,2230272,14925824},{3328,27279370,27279496,27279622,2148231,2148483,262789,262915,263041},{2097174,2097300,2097426,2097552,2097678,10502290,10502416,27313152,29458433,4327042,212992,2441474,2441600},{4196994,4197120,6342401,81936,82062,2311426,2311552,4456455,4456707,12861697,425984},{8390916,8391168,27262976,2130451,2130577,2130829,2131585,6505600,245765,245891,8650881,17055745},{12584581,12584707,12584833,54525952,6324368,14729358,10698887,10699013,10699139}};
 long long sum=0, cc=0,rr=0; for(int a=0;a<m;a++){
  vector<V> z;int k=0;
  for(int i=0;i<7;i++){for(u p:dom[(a-c[i]+m)%m]){V t;for(u q:f[i]){int l=loc[p+q];assert(l>=0);t.push_back(u(l));}z.push_back(move(t));}for(int j=0;j<i;j++)k+=kos[(a-c[i]-c[j]+2*m)%m].size();}
  int r=rank2(z,cod[a].size());assert(r==int(z.size())-k);sum+=r;cc+=z.size();rr+=cod[a].size();
 }cout<<"B "<<sum<<" / "<<cc<<" columns, "<<rr<<" rows"<<endl;
}
void C(){
 const int m=529; vector<V> dom(m),cod(m);vector<int> loc(23*23*23*23,-1);
 auto g=[](int a,int b,int c,int d){return (a+11*c+4*d)%23+23*((b+10*c+7*d)%23);};
 auto sub=[](int a,int b){return (a%23+23-b%23)%23+23*((a/23+23-b/23)%23);};
 auto enc=[](int a,int b,int c,int d){return a+23*(b+23*(c+23*d));};
 for(int a=0;a<23;a++)for(int b=0;b<23;b++)for(int c=0;c<23;c++)for(int d=0;d<23;d++){int i=g(a,b,c,d);u p=enc(a,b,c,d);if(a+b+c+d<=45)dom[i].push_back(p);if(a+b+c+d<=68){loc[p]=int(cod[i].size());cod[i].push_back(p);}}
 const int grades[]={391,434,377,272,36,516,394};
 V f[4][7]; uint32_t s=63841;
 for(auto& row:f)for(int j=0;j<7;j++)list(23,[&](int a,int b,int c,int d){if(g(a,b,c,d)==grades[j]){s=s*1664525u+1013904223u;if(s>>31)row[j].push_back(enc(a%23,b%23,c%23,d%23));}});
 auto add=[&](u p,u q){int a[4];for(auto& x:a){x=(p%23+q%23)%23;p/=23;q/=23;}return enc(a[0],a[1],a[2],a[3]);};
 long long sum=0,cc=0,rr=0;for(int a=0;a<m;a++){
  vector<V> z;int n=cod[a].size();
  for(int j=0;j<7;j++)for(u p:dom[sub(a,grades[j])]){V t;for(int i=0;i<4;i++)for(u q:f[i][j]){int l=loc[add(p,q)];assert(l>=0);t.push_back(i*n+unsigned(l));}z.push_back(move(t));}
  int r=rank2(z,4*n);assert(r==int(z.size()));sum+=r;cc+=z.size();rr+=4*n;
 }cout<<"C "<<sum<<" / "<<cc<<" columns, "<<rr<<" rows"<<endl;
}
int main(int argc,char**argv){if(argc>1&&argv[1][0]=='B')B();else C();}

```
