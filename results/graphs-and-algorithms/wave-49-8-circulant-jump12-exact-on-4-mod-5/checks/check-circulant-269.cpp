#include <cstdio>
#include <string>
#include <vector>
#include <tuple>
#include <cassert>
#include <unordered_map>
#include <queue>
constexpr int B=24, NN=1<<B;
constexpr int form=(1<<0)|(1<<11)|(1<<12)|(1<<13);
constexpr int prevform=(1<<10)|(1<<11)|(1<<12)|(1<<23);
int go(int s,int x){return (s>>1)|(x<<(B-1));}
int zero(int s){int t=__builtin_popcount(s&form);return t<=1 ? go(s,1-t) : -1;}
int main(){
 constexpr int run=27,cap=6;
 std::vector<unsigned char> seen(NN);
 std::vector<std::pair<int,int>> starts;
 for(int s=0;s<NN;s++){
  if(__builtin_popcount(s&prevform)<=1)continue;
  std::vector<int> chain;
  for(int t=s;t>=0;t=zero(t)){
   assert(!seen[t]); seen[t]=1; chain.push_back(t);
  }
  for(unsigned j=0;j+run<chain.size();j++)starts.push_back({chain[j],chain[j+run]});
 }
 int q=541200; for(int i=0;i<5;i++){
  assert(q>=0&&!seen[q]); seen[q]=1;
  int s=q;for(int j=0;j<run;j++){s=zero(s);assert(s>=0);}
  starts.push_back({q,s});
  q=zero(q);
 }
 assert(q==541200);
 for(int v=0;v<NN;v++) assert(seen[v]);
 assert(starts.size()==583);
 int found=0; size_t total=0;
 for(auto [start,head]:starts){
  using I=std::pair<int,int>;
  std::priority_queue<I,std::vector<I>,std::greater<I>> open;
  std::unordered_map<int,int> dist;
  int root=5*head+run%5,target=5*start+4;
  dist[root]=0;open.push({0,root});
  while(!open.empty()){
   auto [cost,u]=open.top();open.pop(); if(dist[u]!=cost)continue;
   if(u==target){found++;printf("found start %d, cost %d\n",start,cost);break;}
   int s=u/5,l=u%5,t=__builtin_popcount(s&form);
   for(int x=0;x<=1;x++){
    int c=cost+t+x-1;if(c<cost||c>cap)continue;
    int v=5*go(s,x)+(l+1)%5;
    auto f=dist.find(v);
    if(f==dist.end()||f->second>c){dist[v]=c;open.push({c,v});}
   }
  }
  total+=dist.size();
 }
 printf("starts %zu, reachable total %zu, closed residue-4 %d\n",starts.size(),total,found);
 assert(found==0 && total==1627714);
}
