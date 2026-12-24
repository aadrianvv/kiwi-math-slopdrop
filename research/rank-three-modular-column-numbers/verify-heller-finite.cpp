// Exact rank-three Heller certificate (integer arithmetic only).
// Compile: g++ -std=c++17 -O3 verify-heller-finite.cpp -o verify-heller-finite
// Run: ./verify-heller-finite
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <tuple>
#include <unordered_set>
#include <vector>
using namespace std;

using Int = int64_t;
constexpr int MAX = 256;
using Mask = bitset<MAX>;
constexpr Int B = 144403552893600LL; // lcm(1,...,36)
void check(bool yes) { if (!yes) throw logic_error("verification failure"); }

struct Point { int x,y,id; };
int cross(Point p, Point q, Point r) {
    return (q.x-p.x)*(r.y-p.y)-(q.y-p.y)*(r.x-p.x);
}
struct Cut { int i,j,k; };
int D[MAX][MAX]; // absolute determinants
int d;
vector<Point> pts, sym;
Mask fixed_pair;
unordered_set<Mask> seen;
Int polygons, tested, branches;

// Dynamic integer upper bounds b on the excesses above one point per fiber.
// Prove sum <= X by detecting infeasible attempts to reach X+1.
void exclude(vector<int>& b, int X, int T, const vector<Cut>& cuts) {
    ++branches;
    const int slack=accumulate(b.begin(),b.end(),0)-X-1;
    if (slack<0) return;
    Mask charged;
    int lower=0, best=0, denom=1;
    Cut pivot{};
    for (Cut z:cuts) {
        auto [i,j,k]=z;
        const int a=D[j][k], c=D[k][i], e=D[i][j];
        const int need=a*b[i]+c*b[j]+e*b[k]-2*T;
        if (need<=0) continue;
        int mx=max({a,c,e});
        if (need>slack*mx) return;
        if (!charged[i] && !charged[j] && !charged[k]) {
            lower+=(need+mx-1)/mx;
            if (lower>slack) return;
            charged.set(i).set(j).set(k);
        }
        if (need*denom>best*mx) { best=need; denom=mx; pivot=z; }
    }
    check(best>0);
    // At least one of the three contributions to this needed loss is >= best/3.
    auto [i,j,k]=pivot;
    for (auto [u,a]: {pair{i,D[j][k]},pair{j,D[k][i]},pair{k,D[i][j]}}) {
        if (a==0) continue;
        int loss=(best+3*a-1)/(3*a);
        if (b[u]>=loss) {
            b[u]-=loss;
            exclude(b,X,T,cuts);
            b[u]+=loss;
        }
    }
}

// For d<=4 certify H/2 <= 29/10 by at most two triple inequalities.
Int small_bound(const vector<int>& S, const vector<Int>& b) {
    vector<Cut> tri;
    for(int i:S) for(int j:S) if(i<j) for(int k:S) if(j<k) tri.push_back({i,j,k});
    tri.push_back({-1,-1,-1});
    for(Cut first:tri) for(Cut second:tri)
    for(int u:{6,4,3}) for(int v:{6,4,3}) {
        // multiplier numerator over 12
        int left[MAX]; for(int i:S) left[i]=12;
        Int val=12*(B/d);
        for(auto [z,a]: {pair{first,u}, pair{second,v}}) if(z.i>=0) {
            auto [i,j,k]=z;
            left[i]-=a*D[j][k]; left[j]-=a*D[k][i]; left[k]-=a*D[i][j];
            val+=2*a*B;
        }
        for(int i:S) val+=max(0,left[i])*b[i];
        if(10*val<=29*12*B) return 29*(B/10);
    }
    throw logic_error("small dual bound failed");
}

void examine(const Mask& present, const vector<int>& hull) {
    ++polygons;
    vector<int> S;
    int G=0;
    for(Point p:pts) if(present[p.id]) {
        S.push_back(p.id);
        G=max(G,gcd(p.x,p.y));
    }
    const int n=int(S.size());
    check(n<=2*d+1);
    vector<Int> b(pts.size());
    Int ub=B/d;
    for(int i:S) {
        int m=0;
        for(int j:hull) m=max(m,D[i][j]);
        check(0<m && m<=d);
        b[i]=min(B/m,2*B/d);
        ub+=b[i];
    }
    if(d<=4 && 10*ub>29*B) ub=small_bound(S,b);
    check(ub<3*B);
    if(n<=4) return;
    // A violation needs (3-H/2) T <= n-4, and T >= dG/2.
    Int limit=(n-4)*B/(3*B-ub);
    check(limit<10000);
    for(int T=max(12,(d*G+1)/2);T<=limit;++T) {
        Int q=2*T/d+1;
        if(q*q*q<=6*T+8) continue;
        vector<int> bound(pts.size());
        int X=3*T+3-T/d-n;
        int total=0;
        for(int i:S) { bound[i]=int(T*b[i]/B); total+=bound[i]; }
        if(total<=X) continue;
        ++tested;
        vector<Cut> cuts;
        for(int i:S) for(int j:S) if(i<j) for(int k:S) if(j<k)
            if(D[j][k]*bound[i]+D[k][i]*bound[j]+D[i][j]*bound[k]>2*T)
                cuts.push_back({i,j,k});
        exclude(bound,X,T,cuts);
    }
}

void visit(const Mask& present) {
    if(!seen.insert(present).second) return;
    // One monotone hull chain; its negative is the other.
    Point chain[2*MAX];
    int top=0;
    for(Point p:sym) if(present[p.id]) {
        while(top>=2 && cross(chain[top-2],chain[top-1],p)<=0) --top;
        chain[top++]=p;
    }
    vector<int> hull;
    Mask verts;
    for(int i=0;i<top;++i) {
        int u=chain[i].id;
        if(!verts[u]) { hull.push_back(u); verts.set(u); }
    }
    for(int i:hull) for(int j:hull) if(D[i][j]>d) {
        // At least one of these two vertex pairs is absent in any target.
        for(int u:{i,j}) if(!fixed_pair[u]) {
            Mask next=present; next.reset(u); visit(next);
        }
        return;
    }
    examine(present,hull);
    for(int u:hull) if(!fixed_pair[u]) {
        Mask next=present; next.reset(u); visit(next);
    }
}

void run_pair(int h,int k,int a) {
    pts.clear(); sym.clear(); seen.clear(); fixed_pair.reset();
    Mask start;
    for(int x=-d;x<=d;++x) for(int y=0;y<=k;++y)
    if((y>0 || x>0) && abs(k*x-a*y)<=d) {
        int i=int(pts.size()); check(i<MAX);
        pts.push_back({x,y,i});
        sym.push_back({x,y,i}); sym.push_back({-x,-y,i});
        start.set(i);
        if((x==h && y==0)||(x==a && y==k)) fixed_pair.set(i);
    }
    check(fixed_pair.count()==2);
    sort(sym.begin(),sym.end(),[](Point p,Point q) {
        return tie(p.x,p.y)<tie(q.x,q.y);
    });
    for(Point p:pts) for(Point q:pts) D[p.id][q.id]=abs(p.x*q.y-p.y*q.x);
    visit(start);
}

int main() {
    for(int j=1;j<=36;++j) check(B%j==0);
    for(d=2;d<=36;d++) {
        polygons=tested=branches=0;
        for(int h=1;h<=d;++h) if(d%h==0)
            for(int a=0;a<=(d/h)/2;++a) run_pair(h,d/h,a);
        cout<<d<<' '<<polygons<<' '<<tested<<' '<<branches<<endl;
    }
}

