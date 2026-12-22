// D^(3)(B_R) for all R in [lo,hi]: max primitive circuit length over triangles of nonzero lattice points of norm^2<=R
// with the origin strictly inside; usage: ./d3 lo hi.  Exact 64-bit integer arithmetic (the ratio column is informal).
#include <bits/stdc++.h>
using namespace std;typedef long long ll;
int main(int c,char**v){int lo=atoi(v[1]),hi=atoi(v[2]);int M=sqrt(hi)+1;vector<array<int,3>>P;for(int x=-M;x<=M;x++)for(int y=-M;y<=M;y++){int n=x*x+y*y;if(n&&n<=hi)P.push_back({n,x,y});}sort(P.begin(),P.end());
 // incremental: best with max-norm = n
 ll best=2;array<int,6>arg{};size_t i=0;
 while(i<P.size()){int n=P[i][0];size_t j=i;while(j<P.size()&&P[j][0]==n)j++;
  for(size_t a=i;a<j;a++){if(!(P[a][1]>=P[a][2]&&P[a][2]>=0))continue;for(size_t b=0;b<j;b++){ll d=(ll)P[a][1]*P[b][2]-(ll)P[a][2]*P[b][1];if(d<=0)continue;for(size_t e=0;e<j;e++){ll d2=(ll)P[b][1]*P[e][2]-(ll)P[b][2]*P[e][1];if(d2<=0)continue;ll d3=(ll)P[e][1]*P[a][2]-(ll)P[e][2]*P[a][1];if(d3<=0)continue;ll s=d+d2+d3;if(s<=best)continue;s/=__gcd(d,__gcd(d2,d3));if(s>best){best=s;arg={P[a][1],P[a][2],P[b][1],P[b][2],P[e][1],P[e][2]};}}}}
  if(n>=lo){printf("R=%d D3=%lld ratio=%.4f",n,best,best/(2.598076*n));for(int q:arg)printf(" %d",q);puts("");}
  i=j;}}
