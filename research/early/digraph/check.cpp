// Exhaust small minimal strong digraphs and independently reassemble the oriented blocks.
// c++ -std=c++17 -O3 check.cpp -o /tmp/digraph-check && /tmp/digraph-check
#include <algorithm>
#include <cassert>
#include <iostream>
using namespace std;

using Count = long long;
constexpr int limit = 6;
int n, outmask[limit], indegree[limit];
Count totals[limit+1], block[limit+1][limit+1], rebuilt[limit+1];

bool strong() {
    int reach[limit];
    for(int i=0;i<n;++i) reach[i]=outmask[i] | (1<<i);
    for(int i=0;i<n;++i)
        for(int j=0;j<n;++j)
            if(reach[j] & (1<<i)) reach[j] |= reach[i];
    for(int i=0;i<n;++i) if(reach[i] != (1<<n)-1) return false;
    return true;
}

void enumerate_graphs(int row, int arcs) {
    if(row<n) {
        for(int mask=1;mask<(1<<n);++mask) {
            if(mask & (1<<row)) continue;
            int m=arcs+__builtin_popcount(mask);
            if(m+n-row-1>2*n-2) continue;
            outmask[row]=mask;
            for(int j=0;j<n;++j) indegree[j]+=(mask>>j)&1;
            enumerate_graphs(row+1,m);
            for(int j=0;j<n;++j) indegree[j]-=(mask>>j)&1;
        }
        return;
    }
    if(*min_element(indegree,indegree+n)==0 || !strong()) return;
    bool oriented=true;
    for(int i=0;i<n;++i) for(int j=0;j<n;++j) if(outmask[i] & (1<<j)) {
        if(outmask[j] & (1<<i)) oriented=false;
        if(indegree[j]==1 || outmask[i]==(1<<j)) continue;
        outmask[i]^=1<<j;
        bool redundant=strong();
        outmask[i]^=1<<j;
        if(redundant) return;
    }
    int r=2*n-2-arcs;
    assert(0<=r && r<=limit);
    ++totals[r];
    if(oriented) ++block[n][r];
}

Count factorial(int m) {return m<2 ? 1 : m*factorial(m-1);}

// Visit ordered nontrivial blocks. Divide by k! after summing each length.
Count ordered[limit+1][limit+1];
void assemble(int left, int k, int r, Count ways, Count product) {
    int pieces=left+k;
    Count trees=pieces==1 ? 1 : product;
    for(int i=2;i<pieces;++i) trees*=n;
    ordered[k][r]+=ways*trees;
    for(int s=3;s<=left;++s) for(int j=1;j<=s-2;++j) if(block[s][j]) {
        Count choose=factorial(left)/factorial(s)/factorial(left-s);
        assemble(left-s,k+1,r+j,ways*choose*block[s][j],product*s);
    }
}

int main() {
    const Count oeis[]={0,0,1,5,58,1069,27816}; // A130768
    for(n=2;n<=limit;++n) {
        fill(totals,totals+limit+1,0);
        for(auto &row:ordered) fill(row,row+limit+1,0);
        enumerate_graphs(0,0);
        assert(block[n][0]==0);
        assert(block[n][1]==(n==2 ? 0 : n==3 ? 2 : n*(n-1)));
        assemble(n,0,0,1,1);
        Count sum=0;
        cout<<"n="<<n;
        for(int r=0;r<=n-2;++r) {
            rebuilt[r]=0;
            for(int k=0;k<=n;++k) {
                assert(ordered[k][r]%factorial(k)==0);
                rebuilt[r]+=ordered[k][r]/factorial(k);
            }
            assert(rebuilt[r]==totals[r]);
            sum+=totals[r];
            cout<<" "<<totals[r];
        }
        assert(sum==oeis[n]);
        cout<<endl;
    }
}
