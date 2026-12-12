// Count indecomposable period-dividing-two permutations by record sets.
// g++ -O3 -std=c++17 period_two.cpp -o /tmp/period_two
// /tmp/period_two 13
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

constexpr int cap = 20;
using Map = std::array<int,cap>;
using Count = std::uint64_t;
struct Blocks {
    int size;
    Map start{}, next{}, prev{};
    explicit Blocks(int mask, int n) : size(0) {
        for(int i=0; i<n; ++i) if(mask>>i & 1) start[size++]=i;
        for(int j=0; j<size; ++j) {
            int end=(j+1==size ? n : start[j+1]);
            for(int i=start[j];i<end;++i) {
                next[i]=(i+1==end ? start[j] : i+1);
                prev[next[i]]=i;
            }
        }
    }
};
struct Search {
    int n;
    const Blocks &u, &v;
    Map x{}, inv{}, top{};
    explicit Search(int n_,const Blocks &u_,const Blocks &v_) : n(n_),u(u_),v(v_) {
        x.fill(-1); inv.fill(-1);
    }
    void put(int i,int j) {
        assert(x[i]<0 && inv[j]<0);
        x[i]=j; inv[j]=i;
    }
    void undo(int i) { inv[x[i]]=-1; x[i]=-1; }
    // Test the assigned A entries against the record blocks. Keep a
    // lower bound on each successive maximum, allowing holes in A.
    bool possible() const {
        int mx=-1;
        for(int h=0;h<u.size;++h) {
            int s=u.start[h],e=u.prev[s],a=inv[u.next[s]];
            mx=std::max(mx+1,std::min(n-1,e+1));
            for(int t=s+1;t<=e;++t) mx=std::max(mx,inv[u.next[t]]+1);
            if(a>=0) {
                if(a<mx) return false;
                mx=a;
            }
            if(mx>=n) return false;
        }
        return true;
    }
    // Record positions of A = inv o u must match u.
    // Every closed proper prefix of A is forbidden.
    Count leaf() const {
        int mx=-1;
        for(int i=0;i<n;++i) {
            if(x[x[i]]!=u.next[x[v.prev[i]]]) return 0;
            int a=inv[u.next[i]];
            if((a>mx)!=(u.prev[i]>=i)) return 0;
            mx=std::max(mx,a);
            if(i+1<n && mx==i) return 0;
        }
        return 1;
    }
    Count extend() {
        if(!possible()) return 0;
        int i=-1;
        for(int k=0;k<n;++k) if(x[k]<0 && x[v.prev[k]]>=0) {
            int z=u.next[x[v.prev[k]]];
            if(inv[z]>=0) {
                int j=inv[z];
                if(inv[j]>=0 || j>=top[k]) return 0;
                put(k,j);
                Count result=extend();
                undo(k); return result;
            }
            if(i<0 || top[k]<top[i]) i=k;
        }
        if(i<0) return leaf();
        int z=u.next[x[v.prev[i]]];
        Count total=0;
        if(z==i && i<top[i]) {
            put(i,i); total+=extend(); undo(i);
        }
        for(int j=0;j<top[i];++j) {
            if(j==i || j==z || x[j]>=0 || inv[j]>=0 || z>=top[j]) continue;
            put(i,j); put(j,z);
            total+=extend();
            undo(j); undo(i);
        }
        return total;
    }
    // Set B's records, seeding X(v(i))=B(i) once per cycle of v.
    Count seed(int h=0,int lo=0) {
        if(h==v.size) return extend();
        int end=h+1<v.size ? v.start[h+1] : n;
        int first=end==n ? n-1 : std::max(lo,end);
        if(first<lo) return 0;
        Count total=0;
        for(int j=first;j<=n-v.size+h;++j) {
            for(int i=v.start[h];i<end;++i) top[v.next[i]]=j;
            int a=v.next[v.start[h]];
            if(x[a]>=0) {
                if(x[a]==j) total+=seed(h+1,j+1);
            } else if(inv[j]<0) {
                put(a,j);
                if(possible()) total+=seed(h+1,j+1);
                undo(a);
            }
        }
        return total;
    }
    Count run() {
        int s=u.start[u.size-1], t=v.start[v.size-1];
        put(t,s);
        put(v.next[t],n-1);
        if(x[n-1]>=0) {
            if(x[n-1]!=u.next[s]) return 0;
        } else {
            if(inv[u.next[s]]>=0) return 0;
            put(n-1,u.next[s]);
        }
        return possible() ? seed() : 0;
    }
};
Count atoms(int n) {
    if(n==1) return 1;
    std::vector<Blocks> blocks;
    // In a nontrivial indecomposable word the final position is not a record.
    for(int mask=1;mask<(1<<(n-1));mask+=2) blocks.emplace_back(mask,n);
    Count total=0;
    for(const auto &v:blocks) for(const auto &u:blocks) if(u.size<=v.size)
        total+=(u.size==v.size ? 1:2)*Search(n,u,v).run();
    return total;
}
Count brute(int n) {
    Map a{};
    std::iota(a.begin(),a.begin()+n,0);
    auto theta=[n](Map x) {
        Map y{};
        int r=n;
        // Prepend cycles in decreasing order of their maxima.
        for(int i=n-1;i>=0;--i) if(x[i]>=0) {
            int j=i,d=0;
            do {j=x[j];++d;} while(j!=i);
            r-=d;
            for(int k=0;k<d;++k) {
                y[r+k]=j; int t=x[j]; x[j]=-1; j=t;
            }
        }
        return y;
    };
    Count total=0;
    do {
        auto b=theta(theta(a));
        if(std::equal(a.begin(),a.begin()+n,b.begin())) ++total;
    } while(std::next_permutation(a.begin(),a.begin()+n));
    return total;
}
int main(int argc,char **argv) {
    int limit=argc==2 ? std::atoi(argv[1]):13;
    if(limit<1 || limit>cap) return 1;
    Count f[cap+1]={1},d[cap+1]={};
    std::cout<<"n atoms total\n";
    for(int n=1;n<=limit;++n) {
        d[n]=atoms(n);
        for(int i=1;i<=n;++i) f[n]+=d[i]*f[n-i];
        if(n<=10 && f[n]!=brute(n)) return 2;
        std::cout<<n<<" "<<d[n]<<" "<<f[n]<<std::endl;
    }
}
