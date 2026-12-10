// Canonical isomorphism key for full-rank binary representations by hyperplane incidence.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>
extern "C" {
#include "nauty.h"
}
int main(int argc,char**argv){
 assert(argc>=3);
 std::ifstream in(argv[1]);std::ofstream out(argv[2]);assert(in.good()&&out.good());
 std::unordered_set<std::string> seen;
 uint64_t count=0;
 for(std::string l;std::getline(in,l);){
  std::istringstream xx(l);std::vector<int> a;for(int x;xx>>x;)a.push_back(x);
  if(a.empty())continue;
  const int n=a.size(),nv=n+127,m=SETWORDSNEEDED(nv);
  std::vector<graph> g(nv*m),cg(nv*m);
  std::vector<int> lab(nv),ptn(nv,1),orb(nv),col(nv);
  EMPTYGRAPH(g.data(),m,nv);
  std::array<int,128> idx{};idx.fill(-1);
  for(int j=0;j<n;j++){assert(a[j]>0&&a[j]<128&&idx[a[j]]<0);idx[a[j]]=j;}
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
     int k=idx[a[i]^a[j]];
     if(k>j){col[i]++;col[j]++;col[k]++;}
  }
  for(int v=1;v<128;v++){
    int c=0,d=0;
    for(int j=0;j<n;j++)if(!__builtin_parity(v&a[j])){
       ADDONEEDGE(g.data(),j,n+v-1,m);
       c++;d+=col[j];
    }
    col[n+v-1]=1024+64*c+d;
  }
  for(int i=0;i<nv;i++)lab[i]=i;
  std::sort(lab.begin(),lab.end(),[&](int i,int j){return col[i]<col[j];});
  for(int i=0;i<nv-1;i++)ptn[i]=col[lab[i]]==col[lab[i+1]];
  ptn[nv-1]=0;
  DEFAULTOPTIONS_GRAPH(options);
  options.getcanon=TRUE; options.defaultptn=FALSE;
  statsblk stats;
  densenauty(g.data(),lab.data(),ptn.data(),orb.data(),&options,&stats,m,nv,cg.data());
  assert(stats.errstatus==0);
  std::array<int,128> coords;coords.fill(-1);coords[0]=0;
  std::vector<int> span{0};
  int b=0;
  for(int j=0;j<n;j++){
     int x=a[lab[j]];
     if(coords[x]>=0)continue;
     int q=1<<b++;const int N=span.size();
     for(int h=0;h<N;h++){int y=span[h];coords[y^x]=coords[y]^q;span.push_back(y^x);}
  }
  assert(b==7);
  std::string key;for(int j=0;j<n;j++)key.push_back(char(coords[a[lab[j]]]));
  if(seen.insert(key).second)out<<l<<"\n";
  ++count;
  if(count%10000==0)std::cerr<<count<<" checked "<<seen.size()<<" unique\n";
 }
 std::cout<<count<<" checked "<<seen.size()<<" unique\n";
}
