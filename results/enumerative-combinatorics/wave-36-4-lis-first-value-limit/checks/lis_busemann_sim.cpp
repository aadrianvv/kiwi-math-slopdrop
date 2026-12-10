#include <algorithm>
#include <cmath>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
int main() {
  std::mt19937 g(510614); 
  for(int n: {64,256,1024,4096,16384}) {
    int S= n<=1024?30000:n<=4096?15000:5000;
    std::vector<int> a(n),b;
    std::iota(a.begin(),a.end(),1);
    double Y=0, X=0, YY=0, exp_tail=0, joint=0;
    for(int s=0;s<S;s++){
      std::shuffle(a.begin(),a.end(),g);
      b.clear();int mx=0,st=0;
      for(int i=n-1;i>=0;i--){
        auto p=std::lower_bound(b.begin(),b.end(),-a[i]);
        if(p==b.end()){b.push_back(-a[i]); mx=a[i];st=i+1;}
        else *p=-a[i];
      }
      double y=mx/std::sqrt(n),x=st/std::sqrt(n);
      Y+=y; X+=x;YY+=y*y;exp_tail+=(y>1);joint+=(y>1 && x>1);
    }
    std::cout<<n<<" mean Y "<<Y/S<<" sd "<<std::sqrt(YY/S-(Y/S)*(Y/S))
             <<" mean X "<<X/S<<" tail at 1 "<<exp_tail/S<<" joint "<<joint/S<<std::endl;
  }
}
