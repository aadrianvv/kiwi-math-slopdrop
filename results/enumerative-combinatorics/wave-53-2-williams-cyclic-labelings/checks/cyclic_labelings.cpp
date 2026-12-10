#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <unordered_map>
using U=uint64_t;
using I=__uint128_t;
std::string digits(I x){std::string s;do{s+=char(48+x%10);x/=10;}while(x);std::reverse(s.begin(),s.end());return s;}
int main(int argc,char**argv){
  int n=argc>1?std::stoi(argv[1]):6;
  int N=n*(n-1)/2;
  assert(N>0&&N<=28);
  std::vector<std::vector<int>> id(n,std::vector<int>(n));
  int k=0;
  for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)id[i][j]=k++;
  assert(k==N);
  std::vector<std::vector<std::pair<U,U>>> tests(N);
  for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)for(int l=j+1;l<n;++l){
    int q[3]={id[i][j],id[j][l],id[i][l]};
    for(int t=0;t<3;++t){
      U bad=U(1)<<q[(t+1)%3], pred=U(1)<<q[(t+2)%3];
      tests[q[t]].emplace_back(bad|pred,bad);
    }
  }
  std::unordered_map<U,I> prev{{1,1}},next;
  U all=(U(1)<<N)-1;
  for(int t=1;t<N;++t){
    for(auto&[s,num]:prev){
      for(U avail=all^s;avail;avail&=avail-1){
        int e=__builtin_ctzll(avail);
        bool ok=true;
        for(auto[mask,bad]:tests[e])if((s&mask)==bad){ok=false;break;}
        if(ok)next[s|(U(1)<<e)]+=num;
      }
    }
    prev.swap(next);next.clear();
    std::cerr<<n<<" "<<(t+1)<<" "<<prev.size()<<"\n";
  }
  std::cout<<n<<" "<<digits(prev.at(all)*N)<<"\n";
}
