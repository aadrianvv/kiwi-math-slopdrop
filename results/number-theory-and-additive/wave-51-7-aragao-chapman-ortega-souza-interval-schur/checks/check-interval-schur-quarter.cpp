#include <cassert>
#include <array>
#include <cstdio>
#include <cstdint>
#include <algorithm>
using Wide=__uint128_t;
constexpr int k=4;
std::array<std::uint64_t,k> entries{}, sums{};
std::array<int,42> ints{};
long long integer_count=0, half_count=0, quarter_count=0, half_nodes=0,quarter_nodes=0;

struct OddExtension {
    int lo,hi,start,count,depth;
    int col[165]{};
    Wide allowed[k]{};
    Wide conflict[83][k]{};

    OddExtension(int l, int h, int d, const int *c):lo(l),hi(h),start(l+1),
        count((h-start)/2+1),depth(d) {
        assert(l%2==0 && start%2==1 && count<128);
        for(int x=l;x<=h;x+=2)col[x]=c[x/2];
        const Wide full=(Wide(1)<<count)-1;
        for(auto &a:allowed)a=full;
        for(int i=0;i<count;i++){
            int x=start+2*i;
            if(2*x<=hi)allowed[col[2*x]] &= ~(Wide(1)<<i);
            for(int j=i+1;j<count;j++){
                int y=start+2*j;
                auto add=[&](int c){conflict[i][c]|=Wide(1)<<j;conflict[j][c]|=Wide(1)<<i;};
                if(y-x>=lo)add(col[y-x]);
                if(x+y<=hi)add(col[x+y]);
            }
        }
    }

    bool dfs(Wide left){
        ++(depth==1?half_nodes:quarter_nodes);
        if(!left){
            if(depth==2){++quarter_count;return true;}
            ++half_count;
            OddExtension quarter(4,164,2,col);
            return quarter.run();
        }
        int best=-1,bestsize=k+1;
        for(int i=0;i<count;i++)if((left>>i)&1){
            int sz=0;for(auto a:allowed)sz+=int((a>>i)&1);
            if(!sz)return false;
            if(sz<bestsize)best=i,bestsize=sz;
            if(sz==1)break;
        }
        Wide b=Wide(1)<<best;
        for(int c=0;c<k;c++)if((allowed[c]&b)!=0){
            const auto prior=allowed[c];
            allowed[c]&=~conflict[best][c];
            col[start+2*best]=c;
            if(dfs(left^b))return true;
            allowed[c]=prior;
        }
        return false;
    }
    bool run(){return dfs((Wide(1)<<count)-1);}
};

bool search_ints(int x,int used){
    if(x==42){
        ++integer_count;
        OddExtension half(2,82,1,ints.data());
        return half.run();
    }
    const auto b=std::uint64_t(1)<<x;
    for(int c=0;c<std::min(k,used+1);c++)if((sums[c]&b)==0){
        auto a=entries[c],d=sums[c];
        ints[x]=c;entries[c]|=b;sums[c]|=entries[c]<<x;
        if(search_ints(x+1,std::max(used,c+1)))return true;
        entries[c]=a;sums[c]=d;
    }
    return false;
}
int main(){
    const bool feasible=search_ints(1,0);
    printf("%s scaled [4,164]. Integer restrictions %lld; half-grid colorings %lld; quarter-grid completions %lld. Half/quarter nodes %lld/%lld.\n",
           feasible?"SAT":"UNSAT",integer_count,half_count,quarter_count,half_nodes,quarter_nodes);
    assert(!feasible);
    assert(integer_count==74484 && half_count==10496 && quarter_count==0);
}
