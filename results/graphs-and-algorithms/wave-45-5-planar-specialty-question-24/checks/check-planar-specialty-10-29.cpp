#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>
using namespace std;

using Edges=vector<pair<int,int>>;
constexpr array<int,20> expected={34,38,48,49,53,60,64,69,78,82,
                                  87,93,98,103,112,117,122,127,132,137};
int planar_cap(int n) { return n<3 ? n*(n-1)/2 : 3*n-6; }
int score(const Edges& es,const vector<int>& d,int a=-1,int b=-1) {
    int s=0;
    for(int i=0;i<(int)es.size();i++) if(i!=a&&i!=b)
        s+=min(d[es[i].first],d[es[i].second]);
    return s;
}
Edges decode(const string& s) {
    int n=s[0]-63, k=0;
    assert(n>=5&&n<=12&&s.size()==1+(n*(n-1)/2+5)/6);
    Edges es;
    for(int j=1;j<n;j++)
        for(int i=0;i<j;i++,k++)
            if(((s[1+k/6]-63)>>(5-k%6))&1)es.emplace_back(i,j);
    assert(es.size()==planar_cap(n));
    return es;
}
struct RangeCheck {
    int m, target;
    long long partitions=0;
    vector<int> d;
    map<int,set<vector<int>>> exceptional;
    void enumerate(int rem,int cap) {
        const int n0=(m+8)/3, n=d.size();
        if(rem==0) {
            if(n<n0||n>m+1||d.front()>=n)return;
            ++partitions;
            if(n==n0)return; // handled by the triangulation list
            int st=0,U=0;
            for(int i=0;i<n;) {
                int j=i,t=d[i];
                while(j<n&&d[j]==t)st+=d[j++];
                int e=min(planar_cap(j),st/2);
                if(j<n) {
                    const int l=n-j, sl=2*m-st;
                    e=min({e,(st-1)/2,m-l,m-sl+min(planar_cap(l),(sl-1)/2)});
                }
                U+=(t-(j==n?0:d[j]))*e;
                i=j;
            }
            if(U>target)exceptional[n].insert(d);
            return;
        }
        if(n==m+1||n+rem<n0)return;
        for(int a=min(rem,cap);a>=1;a--) {
            d.push_back(a); enumerate(rem-a,a); d.pop_back();
        }
    }
};
int main(){
    array<int,33> basic{},extra{},target{};
    array<int,13> count{};
    long long deleted_graphs=0,extensions=0,total_partitions=0;
    string g;
    while(cin>>g) {
        const int n=g[0]-63;
        auto es=decode(g);
        ++count[n];
        vector<int>d(n+2);
        for(auto [u,v]:es){++d[u];++d[v];}
        int m=es.size();
        basic[m]=max(basic[m],score(es,d));++deleted_graphs;
        for(int i=0;i<m;i++) {
            auto [u,v]=es[i]; --d[u];--d[v];
            basic[m-1]=max(basic[m-1],score(es,d,i));++deleted_graphs;
            for(int j=0;j<i;j++){
                auto [a,b]=es[j];--d[a];--d[b];
                basic[m-2]=max(basic[m-2],score(es,d,i,j));++deleted_graphs;
                ++d[a];++d[b];
            }
            ++d[u];++d[v];
        }
        if(n==9||n==10||n==11) {
            const int goal=(n==9?23:(n==10?26:29));
            for(int a=0;a<n;a++)
                for(int b=(goal==29?n:a);b<(goal==29?n+1:n);b++) {
                    ++d[a];++d[b];++d[n];++d[n+1];
                    int s=score(es,d)+min(d[a],d[n])+min(d[b],d[n+1]);
                    extra[goal]=max(extra[goal],s);
                    --d[a];--d[b];--d[n];--d[n+1];++extensions;
                }
        }
    }
    const array<int,8> counts={1,2,5,14,50,233,1249,7595};
    for(int n=5;n<=12;n++)assert(count[n]==counts[n-5]);
    assert(extra[23]==103&&extra[26]==122&&extra[29]==134);
    // Compare to basic rather than the improved value so the residual
    // profile list can be checked unconditionally in all three orders.
    map<int,map<int,set<vector<int>>>> expected_exceptions;
    expected_exceptions[23][11].insert({5,5,5,5,5,5,5,5,4,1,1});
    expected_exceptions[26][12].insert({5,5,5,5,5,5,5,5,5,5,1,1});
    expected_exceptions[29][13].insert({5,5,5,5,5,5,5,5,5,5,5,2,1});
    for(int m=10;m<=29;m++) {
        RangeCheck r{m,basic[m]};
        r.enumerate(2*m,m);
        total_partitions+=r.partitions;
        assert(r.exceptional==expected_exceptions[m]);
        target[m]=max(basic[m],extra[m]);
        assert(target[m]==expected[m-10]);
        cout<<m<<" "<<target[m]<<" (minimal-order "<<basic[m]<<")\n";
    }
    cout<<"Checked "<<deleted_graphs<<" triangulation subgraphs, "
        <<extensions<<" pendant extensions, and "<<total_partitions
        <<" retained degree partitions.\n";
}
