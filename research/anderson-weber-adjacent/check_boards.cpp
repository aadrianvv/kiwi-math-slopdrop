// Exhaust all possible tested-pair graphs up to independent row/column relabelling.
// Compile with c++ -std=c++17 -O3 check_boards.cpp -o check_boards && ./check_boards
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
using namespace std;

constexpr int N=6;
using Vec=array<int,N>;
int n, V, R[N], pop[1<<N], count_boards, bestA, bestD, first_negative;
int least[N*N+1];
constexpr int inf=1'000'000'000;

inline int edge(int i,int j){return R[i]>>j&1;}

void board(){
    count_boards++;
    Vec p{},d{},e{};
    iota(p.begin(),p.begin()+n,0);
    int m=0;
    for(int i=0;i<n;i++){
        d[i]=pop[R[i]];
        m+=d[i];
        for(int j=0;j<n;j++)e[j]+=edge(i,j);
    }
    if(*max_element(d.begin(),d.end())==n || *max_element(e.begin(),e.end())==n)
        return; // Full row or column: ordinary and both merged survivals zero.

    // Total pure-triple and double losses over all permutations, i.e. n! times A,B.
    int a=0,b=0;
    do {
        int u=-1;
        for(int i=0;i<n;i++) if(edge(i,p[i])){
            if(u!=-1){u=-2;break;}
            u=i;
        }
        if(u==-1){
            for(int i=0;i<n;i++){
                int x=0;
                for(int k=0;k<n;k++)x+=edge(i,p[k])*edge(k,p[i]);
                int l=d[i]+e[p[i]];
                a+=(n-2)*l-d[i]*e[p[i]]+x;
                b+=l-x;
            }
        }else if(u>=0){
            int c=0;
            for(int k=0;k<n;k++)c+=(1-edge(u,p[k]))*(1-edge(k,p[u]));
            a-=(n-d[u])*(n-e[p[u]])-c;
        }
    }while(next_permutation(p.begin(),p.begin()+n));
    bestA=min(bestA,a);
    bestD=min(bestD,a+b);
    if(a+b<0)first_negative=min(first_negative,m);
    least[m]=min(least[m],a+b);
}

void enumerate(int i,int ties){
    if(i==n){board(); return;}
    for(int r=0;r<V;r++){
        // Row degrees nonincreasing, binary values nonincreasing within a tie.
        if(i>0 && (pop[r]>pop[R[i-1]] || (pop[r]==pop[R[i-1]] && r>R[i-1])))continue;
        // Lexicographic column order: MSB column first, larger first.
        // Bit j in ties means columns j+1,j have equal prefixes.
        if(ties & r & ~(r>>1))continue;
        R[i]=r;
        enumerate(i+1,ties & ~(r^(r>>1)));
    }
}

int main(){
    for(n=3;n<=6;n++){
        V=1<<n;
        for(int r=0;r<V;r++)pop[r]=__builtin_popcount((unsigned)r);
        count_boards=bestA=bestD=0;
        first_negative=inf;
        fill_n(least,N*N+1,inf);
        enumerate(0,(V>>1)-1);
        cout<<n<<": boards="<<count_boards<<" min_A*factorial="<<bestA
            <<" min_D*factorial="<<bestD<<" first_negative_m="<<first_negative
            <<"\nmin_D*factorial (no full row/col, m=1,...,2n-3):";
        for(int t=1;t<=2*n-3;t++)cout<<' '<<least[t];
        cout<<endl;
    }
}
