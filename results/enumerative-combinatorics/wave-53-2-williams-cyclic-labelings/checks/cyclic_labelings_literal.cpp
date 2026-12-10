#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
int main(){
  for(int n=3;n<=6;++n){
    const int N=n*(n-1)/2;
    std::vector<std::vector<int>> idx(n,std::vector<int>(n));
    int q=0;
    for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)idx[i][j]=q++;
    std::vector<std::array<int,3>> triples;
    for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)for(int k=j+1;k<n;++k)
      triples.push_back({idx[i][j],idx[j][k],idx[i][k]});
    std::vector<int> labels(N,0);
    // Rotate labels so edge zero is labeled 1.
    labels[0]=1;
    auto visit=[&](auto&& recur,int label)->uint64_t{
      if(label>N)return 1;
      uint64_t out=0;
      for(int e=1;e<N;++e)if(!labels[e]){
        labels[e]=label;
        bool ok=true;
        for(auto[a,b,c]:triples)if((a==e||b==e||c==e)&&labels[a]&&labels[b]&&labels[c]){
          int x=labels[a],y=labels[b],z=labels[c];
          if(!((x<y&&y<z)||(y<z&&z<x)||(z<x&&x<y))){ok=false;break;}
        }
        if(ok)out+=recur(recur,label+1);
        labels[e]=0;
      }
      return out;
    };
    uint64_t ans=visit(visit,2)*N;
    const uint64_t expected[]={3,48,5150,4218480};
    assert(ans==expected[n-3]);
    std::cout<<n<<" "<<ans<<" direct triple checking matches\n";
  }
}
