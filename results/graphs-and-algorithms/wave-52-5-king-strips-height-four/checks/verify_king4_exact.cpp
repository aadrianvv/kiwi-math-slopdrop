#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
constexpr int N=65536,INF=1<<27;
int pop(int x){return __builtin_popcount((unsigned)x);}
bool good(const array<int,5>& p){
 std::array<std::array<int,3>,4> h{};
 for(int y=0;y<4;y++)for(int x=0;x<5;x++)for(int j=0;j<4;j++)if(p[x]>>j&1){
  int d=max(abs(x-2),abs(y-j));
  if(d<3)h[y][d]++;
 }
 for(int y=0;y<4;y++)for(int z=0;z<y;z++)if(h[y]==h[z])return false;
 return true;
}
constexpr int pa[6]={1,0,0,8,0,0},pb[6]={8,0,0,1,0,0};
int tag(int old,int t,int mask){
 int out=0;
 if((old&1)&&mask==pa[t%6])out|=1;
 if((old&2)&&mask==pb[t%6])out|=2;
 return out;
}
int main(){
 vector<vector<int>> E(N);
 for(int u=0;u<N;u++){
  array<int,5> p={u>>12,(u>>8)&15,(u>>4)&15,u&15,0};
  for(int j=0;j<16;j++){p[4]=j;if(good(p))E[u].push_back((16*u+j)&65535);}
 }
 long long ec=0;for(auto& xs:E)ec+=xs.size();
 assert(ec==844416);
 vector<bool> accept(N);
 for(int u=0;u<N;u++){
  int v=(16*u)&65535;
  accept[u]=binary_search(E[u].begin(),E[u].end(),v)
          &&binary_search(E[v].begin(),E[v].end(),(16*v)&65535);
 }
 vector<int>d(4*N,INF),e(4*N,INF),old;
 for(int a=0;a<16;a++)for(int b=0;b<16;b++)
   d[tag(tag(3,0,a),1,b)*N+16*a+b]=pop(a)+pop(b);
 constexpr int start=24;
 for(int t=2;t<=start+6;t++){
  if(t==start)old=d;
  if(t==start+6){
   for(int i=0;i<4*N;i++)assert(d[i]==(old[i]==INF?INF:old[i]+2));
   printf("All %d states at lengths %d and %d repeat with +2 weight\n",4*N,start,t);
  }
  if(t>=9){
   int v=INF,dev=INF;
   for(int u=0;u<N;u++)if(accept[u]){
    dev=min(dev,d[u]);
    for(int q=0;q<4;q++)v=min(v,d[q*N+u]);
   }
   if(t%3==1)assert(v==t/3+1&&dev==t/3+3);
   else assert(v==t/3+2);
   printf("n=%d local lower=%d deviant lower=%d\n",t,v,dev);
  }
  fill(e.begin(),e.end(),INF);
  for(int q=0;q<4;q++)for(int u=0;u<N;u++)if(d[q*N+u]!=INF)
   for(int v:E[u]){
    int j=v&15,newq=tag(q,t,j),val=d[q*N+u]+pop(j);
    e[newq*N+v]=min(e[newq*N+v],val);
   }
  swap(d,e);
 }
}
