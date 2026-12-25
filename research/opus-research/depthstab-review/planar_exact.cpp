// Exact planar computations for finitely supported P (integer coordinates, integer weights; int64/int128 only).
//  Pi(P)   : (A) max over all vertices of the arrangement of lines through pairs of atoms (and the atoms) of the exact
//                closed-halfplane depth; (B) min over covers by three open half-planes of the largest mass (valid if Pi<1/2)
//  dist(P) : exact TV distance to M_2 by   dist = min over covers of sum_i (1/3-q_i)_+ , q_i = mass of i-th vertex region
// Covers are enumerated up to combinatorial type: three concurrent lines avoiding the atoms, common point in every cell.
// Usage: planar_exact check SEED NCASES | planar_exact climb SEED NPTS RESTARTS STEPS
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef __int128 LL;
struct Pt{ll x,y;}; static int sg(LL a){return (a>0)-(a<0);}
struct Vtx{ll X,Y,W;};                       // point (X/W,Y/W), W>0
struct Type{unsigned v[3],s[3];};            // V_0,V_1,V_2 and overlap sectors; s[i] lies in H_i and H_{i+1}
struct Conf{vector<Pt> p; vector<Vtx> vt; vector<Type> ty;};
static vector<Vtx> vertices(const vector<Pt>&p){
  int n=p.size(); vector<array<ll,3>> L; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ll a=p[j].y-p[i].y,b=p[i].x-p[j].x; L.push_back({a,b,a*p[i].x+b*p[i].y});}
  set<array<ll,3>> S; for(auto&q:p)S.insert({q.x,q.y,1});
  for(size_t i=0;i<L.size();i++)for(size_t j=i+1;j<L.size();j++){ll W=L[i][0]*L[j][1]-L[j][0]*L[i][1]; if(!W)continue;
    ll X=L[i][2]*L[j][1]-L[j][2]*L[i][1],Y=L[i][0]*L[j][2]-L[j][0]*L[i][2]; if(W<0){W=-W;X=-X;Y=-Y;}
    ll g=__gcd(__gcd(llabs(X),llabs(Y)),W); S.insert({X/g,Y/g,W/g});}
  vector<Vtx> r; for(auto&a:S)r.push_back({a[0],a[1],a[2]}); return r;}
static ll depth(const vector<Pt>&p,const vector<ll>&w,const Vtx&v){ // min over closed half-planes; the minimum is reached at generic normals
  int n=p.size(); vector<pair<ll,ll>> d(n); ll at=0; vector<int> id; for(int i=0;i<n;i++){d[i]={p[i].x*v.W-v.X,p[i].y*v.W-v.Y}; if(d[i].first==0&&d[i].second==0)at+=w[i]; else id.push_back(i);}
  if(id.empty())return at; ll best=LLONG_MAX;
  for(int i:id)for(int s=-1;s<=1;s+=2)for(int t=-1;t<=1;t+=2){ll a=-s*d[i].second,b=s*d[i].first; ll ra=-t*b,rb=t*a; ll m=at;
    for(int j:id){LL k=(LL)d[j].first*a+(LL)d[j].second*b; if(k>0||(k==0&&(LL)d[j].first*ra+(LL)d[j].second*rb>0))m+=w[j];} best=min(best,m);}
  return best;}
static void types(Conf&c){ auto&p=c.p; int n=p.size(); set<array<unsigned,6>> S;
  for(auto&v:c.vt){ vector<pair<ll,ll>> dir;                 // directions of pair lines through v
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){LL a=(LL)p[i].x*v.W-v.X,b=(LL)p[i].y*v.W-v.Y,e=p[j].x-p[i].x,f=p[j].y-p[i].y; if(a*f-b*e==0){ll x=e,y=f; if(y<0||(y==0&&x<0)){x=-x;y=-y;} ll g=__gcd(llabs(x),llabs(y)); dir.push_back({x/g,y/g});}}
    sort(dir.begin(),dir.end(),[](auto&a,auto&b){return a.first*b.second-a.second*b.first>0;}); dir.erase(unique(dir.begin(),dir.end()),dir.end());
    int m=dir.size(); vector<pair<ll,ll>> per; for(int i=0;i<m;i++){auto a=dir[i]; pair<ll,ll> b=i+1<m?dir[i+1]:make_pair(-dir[0].first,-dir[0].second); ll x=a.first+b.first,y=a.second+b.second; if(m==1){x=-a.second;y=a.first;} per.push_back({x,y}); per.push_back({-x,-y});}
    for(auto&e:per){ // o = v + eps*e
      vector<int> s(n),o(n); 
      for(int i=0;i<n;i++){LL y=(LL)p[i].y*v.W-v.Y,x=(LL)p[i].x*v.W-v.X; int t=sg(y); if(!t)t=-sg(e.second); if(!t)t=sg(x); if(!t)t=-sg(e.first); s[i]=t; o[i]=i;}
      auto cr=[&](int i,int j){LL ax=(LL)p[i].x*v.W-v.X,ay=(LL)p[i].y*v.W-v.Y,bx=(LL)p[j].x*v.W-v.X,by=(LL)p[j].y*v.W-v.Y; int z=sg(ax*by-ay*bx); if(!z)z=sg((LL)(-e.first)*(by-ay)-(LL)(-e.second)*(bx-ax)); return z*s[i]*s[j];};
      for(int i=1;i<n;i++)for(int j=i;j>0&&cr(o[j-1],o[j])<0;j--)swap(o[j-1],o[j]);
      for(int a=0;a<n;a++)for(int b=a;b<n;b++)for(int d=b;d<n;d++){unsigned A[6]={0,0,0,0,0,0}; // A1+,A2+,A3+,A1-,A2-,A3-
        for(int k=0;k<n;k++){int i=o[k],q; bool pos=s[i]>0; if(k<a){q=2;pos=!pos;} else if(k<b)q=0; else if(k<d)q=1; else q=2; A[q+(pos?0:3)]|=1u<<i;}
        S.insert({A[0],A[2],A[4],A[1],A[3],A[5]}); S.insert({A[1],A[3],A[5],A[2],A[4],A[0]});}
    }}
  for(auto&a:S)c.ty.push_back({{a[0],a[1],a[2]},{a[3],a[4],a[5]}});}
static ll mass(unsigned m,const vector<ll>&w){ll r=0; while(m){int i=__builtin_ctz(m); r+=w[i]; m&=m-1;} return r;}
// order around o: V0,s0,V1,s1,V2,s2 ; H_i = s_{i-1},V_i,s_i
static void eval(const Conf&c,const vector<ll>&w,ll&T,ll&d3,ll&pi,ll&proofbad){ T=0; for(ll x:w)T+=x; d3=LLONG_MAX; pi=LLONG_MAX; proofbad=0;
  for(auto&t:c.ty){ll q[3],s[3]; for(int i=0;i<3;i++){q[i]=mass(t.v[i],w);s[i]=mass(t.s[i],w);} ll D=0,M=0; for(int i=0;i<3;i++){D+=max(0LL,T-3*q[i]); M=max(M,q[i]+s[i]+s[(i+2)%3]);} d3=min(d3,D); pi=min(pi,M);
    // Theorem 2(b) for this very cover: eta'=M/T-1/3<1/6 -> TV<=4 eta', q_i>=1/3-2eta', strays<=3eta'; J of size 2 -> 2 eta'
    ll e=3*M-T; if(2*e<T){ int J=0; for(int i=0;i<3;i++){J+=(3*q[i]>=T); if(3*q[i]<T-2*e)proofbad++;} if(3*(s[0]+s[1]+s[2])>3*e)proofbad++; if(D>4*e||(J==2&&D>2*e)||(J==3&&D))proofbad++; } } }
int main(int c,char**v){ string mode=v[1]; mt19937_64 R(atoll(v[2])); auto rnd=[&](int a,int b){return (ll)(a+(ll)(R()%(b-a+1)));};
  if(mode=="check"){int N=atoi(v[3]),bad=0,near=0; double hi=0,lo=1e9; ll pb=0;
    for(int k=0;k<N;k++){Conf C; int n=rnd(3,8); set<pair<ll,ll>> S; int kind=k%4;
      while((int)S.size()<n){ll x,y; if(kind==0){x=rnd(-9,9);y=rnd(-9,9);} else if(kind==1){int g=rnd(0,3); ll a[4][2]={{0,0},{20,0},{0,20},{7,7}}; x=a[g][0]+rnd(-3,3);y=a[g][1]+rnd(-3,3);} else if(kind==2){x=rnd(-3,3);y=rnd(-3,3);} else {x=rnd(-9,9);y=0; if(S.empty())y=5;} S.insert({x,y});}
      for(auto&a:S)C.p.push_back({a.first,a.second}); C.vt=vertices(C.p); if(kind==3&&C.vt.size()<2)continue; types(C);
      for(int r=0;r<6;r++){vector<ll> w(n); for(auto&x:w)x=rnd(r%2?1:5,r%2?20:9); ll T,d,pi,b; eval(C,w,T,d,pi,b); ll dp=0; for(auto&q:C.vt)dp=max(dp,depth(C.p,w,q)); pb+=b;
        bool ok=2*dp<T?(dp==pi):(2*pi>=T); ll e=3*dp-T; ok=ok&&e>=0&&d>=e; ok=ok&&(2*e<T?d<=4*e:d<=4*e); if(!ok){bad++; printf("BAD n=%d kind=%d T=%lld depth=%lld cover=%lld dist*3T=%lld\n",n,kind,T,dp,pi,d);}
        if(e>0){hi=max(hi,(double)d/e);lo=min(lo,(double)d/e);} if(2*e<T)near++; }}
    printf("check: seed %s, %d configurations x 6 weights, %d with eta<1/6; violations %d; violations of the per-cover claims of 2(b): %lld; dist/eta in [%.4f, %.4f]\n",v[2],N,near,bad,pb,lo,hi);}
  else {int n=atoi(v[3]),RS=atoi(v[4]),ST=atoi(v[5]); double best=0; for(int z=0;z<RS;z++){Conf C; set<pair<ll,ll>> S; while((int)S.size()<n)S.insert({rnd(0,12),rnd(0,12)}); for(auto&a:S)C.p.push_back({a.first,a.second}); C.vt=vertices(C.p); types(C);
      vector<ll> w(n); for(auto&x:w)x=rnd(0,60); auto val=[&](const vector<ll>&u){ll T,d,pi,b; eval(C,u,T,d,pi,b); ll e=3*pi-T; if(T<=0||e<=0||2*e>=T)return 0.0; return (double)d/e;};
      double cur=val(w); for(int s=0;s<ST;s++){auto u=w; int m=rnd(1,3); while(m--){int i=rnd(0,n-1); u[i]=max(0LL,u[i]+rnd(-6,6)); if(rnd(0,9)==0)u[i]=0;} double q=val(u); double Tm=0.05*(1-(double)s/ST); if(q>=cur||exp((q-cur)/(Tm+1e-9))*1e6>(double)rnd(0,1000000)){w=u;cur=q;}
        if(cur>best+1e-9){best=cur; ll T,d,pi,b; eval(C,w,T,d,pi,b); printf("ratio %.5f  T=%lld 3T*dist=%lld 3T*eta=%lld :",best,T,d,3*pi-T); for(int i=0;i<n;i++)printf(" (%lld,%lld):%lld",C.p[i].x,C.p[i].y,w[i]); puts(""); fflush(stdout);} } }
    printf("climb: n=%d best ratio %.5f\n",n,best);}
}
