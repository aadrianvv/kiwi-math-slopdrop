#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
int main() {
    const std::vector<int> b{2,3,4,5,6,7,4,6,8};
    int L=1; for(auto v: b) L=std::lcm(L,v);
    int total=0;
    for(int m=1;m<=L/2;++m) {
        for(int mask=0;mask<(1<<b.size());++mask) {
            std::vector<int>a=b;
            for(int i=0;i<int(b.size());++i) a[i]=(mask>>i)&1? L:b[i]+2*m;
            int D=std::accumulate(a.begin(),a.end(),0)-std::accumulate(b.begin(),b.end(),0);
            std::vector<__int128> f(D+1); f[0]=1;
            for(int i=0;i<int(b.size());++i) {
                for(int j=D;j>=a[i];--j) f[j]-=f[j-a[i]];
                for(int j=b[i];j<=D;++j) f[j]+=f[j-b[i]];
            }
            if(std::any_of(f.begin(),f.end(),[](__int128 v){return v<0;})) {
                std::cout<<"Certificate fails at m="<<m<<" mask="<<mask<<"\n";
                return 1;
            }
            ++total;
        }
    }
    std::cout<<total<<" mixed quotients checked for width three.\n";
}
