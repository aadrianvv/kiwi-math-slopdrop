// Independent enumeration of convex geometries on {0..5} up to relabelling.
// Method: every convex geometry is generated (under intersection) by the prefixes of
// its maximal chains, i.e. by a set of linear orders.  Start from one chain and join
// one linear order at a time.  Prints the canonical masks, sorted, and checks the
// labelled total sum 720/|Aut| (known: 133059751 labelled antimatroids on 6 points).
// g++ -O2 -std=c++17 enumerate.cpp -o enumerate && ./enumerate > geoms6.txt
#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <unordered_set>
#include <unordered_map>
typedef uint64_t u64;
static int P[720][6]; static u64 T[720][8][256]; static uint8_t chain[720][5];
static u64 act(int p,u64 m){u64 r=0;for(int k=0;k<8;k++)r|=T[p][k][(m>>(8*k))&255];return r;}
static u64 canon(u64 m,int*aut){u64 b=~0ull;int c=0;for(int p=0;p<720;p++){u64 v=act(p,m);if(v<b){b=v;c=1;}else if(v==b)c++;}if(aut)*aut=c;return b;}
static bool geometry(u64 m){
  if(!(m&1)||!(m>>63&1))return false;
  for(int s=0;s<64;s++)if(m>>s&1){
    bool e=s==63;for(int x=0;x<6;x++)if(!(s>>x&1)&&(m>>(s|1<<x)&1))e=true;
    if(!e)return false;
    for(int t=0;t<64;t++)if((m>>t&1)&&!(m>>(s&t)&1))return false;}
  return true;}
int main(){
  int a[6]={0,1,2,3,4,5},n=0;
  do{for(int i=0;i<6;i++)P[n][i]=a[i];int s=0;for(int i=0;i<5;i++){s|=1<<a[i];chain[n][i]=s;}
    for(int k=0;k<8;k++)for(int b=0;b<256;b++){u64 r=0;for(int j=0;j<8;j++)if(b>>j&1){int S=8*k+j,U=0;for(int i=0;i<6;i++)if(S>>i&1)U|=1<<a[i];r|=1ull<<U;}T[n][k][b]=r;}
    n++;}while(std::next_permutation(a,a+6));
  u64 c0=1|(1ull<<63);for(int i=0;i<5;i++)c0|=1ull<<chain[0][i];
  std::unordered_set<u64> seen;std::vector<u64> q;u64 s0=canon(c0,0);seen.insert(s0);q.push_back(s0);
  std::unordered_set<u64> loc,raw;raw.reserve(1<<22);
  for(size_t h=0;h<q.size();h++){
    u64 F=q[h];uint8_t el[64];int k=0;for(int s=0;s<64;s++)if(F>>s&1)el[k++]=s;
    loc.clear();
    for(int p=0;p<720;p++){u64 G=F;for(int i=0;i<5;i++){int c=chain[p][i];if(F>>c&1)continue;for(int j=0;j<k;j++)G|=1ull<<(el[j]&c);}
      if(G!=F)loc.insert(G);}
    for(u64 G:loc){if(raw.size()>12000000)raw.clear();if(!raw.insert(G).second)continue;u64 c=canon(G,0);if(seen.insert(c).second)q.push_back(c);}
  }
  std::sort(q.begin(),q.end());u64 tot=0;long bad=0;
  for(u64 m:q){int au;canon(m,&au);tot+=720/au;if(!geometry(m))bad++;printf("%llu\n",(unsigned long long)m);}
  fprintf(stderr,"classes %zu labelled %llu non-geometries %ld\n",q.size(),(unsigned long long)tot,bad);
}
