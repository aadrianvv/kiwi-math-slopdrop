// Exhaustive exact check of Pach-Tardos Conjecture 3 on shifted closed pairs.
// Usage: verify m r part < vectors      (vectors: lines of m nondecreasing alphabet sizes)
//   part=1: require  |A||B| <= best ball product for every closed shifted pair (all coords relevant)
//   part=2: require  |A||B| <  best ball product for every NON-ball such pair.
// Families are up-sets of AGREEMENT sets X subset of {0..m-1}; coordinate 0 is the most favourable
// (smallest alphabet).  |A| = sum_{X in U} prod_{i not in X} (p_i - 1).
// Closed pairs (U = dual_r V, V = dual_r U), shifted toward smaller indices, are generated as
//   U = Phi_r( Phi_{r-1}( ... Phi_2(W) ) ),  W any shifted up-set on m-r+1 coordinates,
// where Phi_s(W) = dual_s(W)  u  { X+{new coord 0} : X in dual_{s-1}(W) }  (Lemmas A,B in STATUS.md).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 u128;
typedef array<uint64_t,16> Fam;               // up to 10 coordinates (1024 subsets)
typedef array<uint64_t,2> B7;                 // up to 7 coordinates
struct H{size_t operator()(const B7&b)const{uint64_t h=b[0]*0x9E3779B97F4A7C15ull; h^=(b[1]+0x632BE59BD9B4E019ull)*0xC2B2AE3D27D4EB4Full; return h^(h>>29);}};
static inline bool get7(const B7&b,int i){return b[i>>6]>>(i&63)&1;}
static inline void st7(B7&b,int i){b[i>>6]|=1ull<<(i&63);}
static inline bool getF(const Fam&b,int i){return b[i>>6]>>(i&63)&1;}
static inline void stF(Fam&b,int i){b[i>>6]|=1ull<<(i&63);}
const int RMAX=12;
vector<B7> bits[8]; vector<pair<int,int>> Lp[8]; unordered_map<B7,int,H> ix[8]; vector<int> D[8][RMAX+1];
void build(){
  bits[0]={B7{0,0},B7{1,0}}; Lp[0]={{0,0},{0,0}}; ix[0][bits[0][0]]=0; ix[0][bits[0][1]]=1;
  for(int r=0;r<=RMAX;r++) D[0][r]= r==0? vector<int>{1,1}: vector<int>{1,0};
  for(int n=1;n<=7;n++){
    int m=1<<(n-1); auto&P=bits[n-1]; int K=P.size();
    vector<B7> sh(K); for(int k=0;k<K;k++){B7 b{0,0};for(int S=0;S<m;S++)if(get7(P[k],S))for(int i=0;i<n-1;i++)if(!(S>>i&1))st7(b,S|1<<i); sh[k]=b;}
    for(int i1=0;i1<K;i1++)for(int i0=0;i0<K;i0++){
      if((P[i0][0]&~P[i1][0])|(P[i0][1]&~P[i1][1]))continue;   // up-set: U0 subset U1
      if((sh[i1][0]&~P[i0][0])|(sh[i1][1]&~P[i0][1]))continue; // shifted: last coord replaced by any other
      Lp[n].push_back({i0,i1});
    }
    int M=Lp[n].size(); bits[n].resize(M);
    for(int k=0;k<M;k++){B7 b{0,0};int a=Lp[n][k].first,q=Lp[n][k].second;for(int S=0;S<m;S++){if(get7(P[a],S))st7(b,S);if(get7(P[q],S))st7(b,S|m);}bits[n][k]=b; ix[n][b]=k;}
    B7 full{0,0}; for(int S=0;S<2*m;S++)st7(full,S); int fullidx=ix[n].at(full);
    for(int r=0;r<=RMAX;r++){ D[n][r].assign(M,0);
      for(int k=0;k<M;k++){
        if(r==0){D[n][r][k]=fullidx;continue;}
        int u0=Lp[n][k].first,u1=Lp[n][k].second;
        int d0=D[n-1][r][u1]; int x=D[n-1][r][u0], y=D[n-1][r-1][u1];
        B7 b{P[x][0]&P[y][0],P[x][1]&P[y][1]}; int d1=ix[n-1].at(b);
        B7 bb{0,0}; for(int S=0;S<m;S++){if(get7(P[d0],S))st7(bb,S);if(get7(P[d1],S))st7(bb,S|m);}
        D[n][r][k]=ix[n].at(bb);
      }}
  }
}
static inline B7 toB7(const Fam&F,int k,int off){ // bits [off, off+2^k)
  B7 b{0,0}; int L=1<<k; for(int S=0;S<L;S++) if(getF(F,off+S)) st7(b,S); return b;}
Fam fromB7(const B7&b,int k){Fam F{}; for(int S=0;S<(1<<k);S++) if(get7(b,S)) stF(F,S); return F;}
Fam lowhalf(const Fam&F,int k){Fam G{}; int h=1<<(k-1); for(int S=0;S<h;S++) if(getF(F,S)) stF(G,S); return G;}
Fam highhalf(const Fam&F,int k){Fam G{}; int h=1<<(k-1); for(int S=0;S<h;S++) if(getF(F,S+h)) stF(G,S); return G;}
Fam combine(const Fam&A,const Fam&Bf,int k){Fam G{}; int h=1<<(k-1); for(int S=0;S<h;S++){ if(getF(A,S)) stF(G,S); if(getF(Bf,S)) stF(G,S+h);} return G;}
Fam AND(const Fam&a,const Fam&b){Fam c; for(int i=0;i<16;i++)c[i]=a[i]&b[i]; return c;}
Fam ALL(int k){Fam F{}; for(int S=0;S<(1<<k);S++) stF(F,S); return F;}
// dual_r(F) = { Y : |X cap Y| >= r for all X in F }, F shifted up-set on k coords
Fam dualF(const Fam&F,int k,int r){
  if(r<=0) return ALL(k);
  if(k<=7){ B7 b=toB7(F,k,0); return fromB7(bits[k][D[k][min(r,RMAX)][ix[k].at(b)]],k); }
  Fam F0=lowhalf(F,k),F1=highhalf(F,k);
  Fam R0=dualF(F1,k-1,r); Fam R1=AND(dualF(F0,k-1,r),dualF(F1,k-1,r-1));
  return combine(R0,R1,k);
}
// Phi_s(W): new most favourable coordinate 0; old coordinate i becomes i+1
Fam phi(const Fam&W,int k,int s){
  Fam a=dualF(W,k,s), b=dualF(W,k,s-1), U{};
  for(int S=0;S<(1<<k);S++){ if(getF(a,S)) stF(U,2*S); if(getF(b,S)) stF(U,2*S+1); }
  return U;
}
bool allRelevant(const Fam&F,int k){
  for(int i=0;i<k;i++){ bool irr=true; for(int S=0;S<(1<<k)&&irr;S++) if(!(S>>i&1)) if(getF(F,S)!=getF(F,S|1<<i)) irr=false; if(irr) return false; }
  return true;}
int ballRadius(const Fam&F,int k){ // returns i if F = {X : |X| >= k-i}, else -1
  for(int s=0;s<=k;s++){ bool ok=true; for(int S=0;S<(1<<k)&&ok;S++) if(getF(F,S)!=(__builtin_popcount(S)>=s)) ok=false; if(ok) return k-s; }
  return -1;}
// exact 256-bit compare of a*b vs c*d
static inline void mul(u128 a,u128 b,u128&hi,u128&lo){
  uint64_t a0=(uint64_t)a,a1=(uint64_t)(a>>64),b0=(uint64_t)b,b1=(uint64_t)(b>>64);
  u128 p00=(u128)a0*b0,p01=(u128)a0*b1,p10=(u128)a1*b0,p11=(u128)a1*b1;
  u128 mid=(p00>>64)+(uint64_t)p01+(uint64_t)p10;
  lo=(p00&(u128)0xFFFFFFFFFFFFFFFFull)|(mid<<64);
  hi=p11+(p01>>64)+(p10>>64)+(mid>>64);}
static inline int cmpprod(u128 a,u128 b,u128 c,u128 d){u128 h1,l1,h2,l2;mul(a,b,h1,l1);mul(c,d,h2,l2); if(h1!=h2)return h1<h2?-1:1; if(l1!=l2)return l1<l2?-1:1; return 0;}
string u2s(u128 x){ if(!x) return "0"; string s; while(x){s+=char('0'+(int)(x%10)); x/=10;} reverse(s.begin(),s.end()); return s;}
int main(int argc,char**argv){
  int m=atoi(argv[1]), r=atoi(argv[2]), part=atoi(argv[3]);
  build();
  vector<vector<int>> vecs; { string line; while(getline(cin,line)){ istringstream is(line); vector<int> v; int x; while(is>>x) v.push_back(x); if((int)v.size()==m) vecs.push_back(v);} }
  int NV=vecs.size(); int base=min(m,7);
  // per-vector count tables at level base for coordinates 0..base-1 (computed lazily, one vector at a time
  // when the closed pairs are collected first; kept for all vectors in streaming mode, where NV is small)
  auto mkcnt=[&](int v){ vector<u128> prev={0,1};
    for(int n=1;n<=base;n++){ vector<u128> cur(Lp[n].size()); u128 w=vecs[v][n-1]-1; for(size_t k=0;k<Lp[n].size();k++) cur[k]=w*prev[Lp[n][k].first]+prev[Lp[n][k].second]; prev=cur; }
    return prev; };
  vector<vector<u128>> cnt(NV);
  // best ball products (exact). Ball on prefix T=[0,kk), radius i: prod_{j>=kk} p_j * sum_{s<=i} e_s(p_j-1, j<kk)
  vector<u128> bestA(NV),bestB(NV);
  for(int v=0;v<NV;v++){ u128 bA=0,bB=0;
    for(int kk=r;kk<=m;kk++){ vector<u128> e(kk+1,0); e[0]=1; for(int j=0;j<kk;j++){u128 w=vecs[v][j]-1; for(int s=j+1;s>=1;s--) e[s]+=e[s-1]*w;}
      u128 out=1; for(int j=kk;j<m;j++) out*=vecs[v][j];
      vector<u128> ball(kk+1); u128 acc=0; for(int i=0;i<=kk;i++){acc+=e[i]; ball[i]=acc*out;}
      for(int i=0;i<=kk-r;i++){int j=kk-r-i; if(cmpprod(ball[i],ball[j],bA,bB)>0){bA=ball[i];bB=ball[j];}}
    } bestA[v]=bA; bestB[v]=bB;
    if(getenv("MUTATION_TEST")) bestB[v]=bestB[v]*7/10;   // self-test: must then report violations
  }
  int k0=m-r+1; long long nW=0,nClosed=0,nNonBallRel=0,nBall=0,viol=0; double worst=0; vector<int> worstv;
  int nblk = m>7 ? 1<<(m-7) : 1;
  auto countF=[&](const Fam&F,int v,const vector<int>&blk)->u128{
    if(m<=7) return cnt[v][blk[0]];
    u128 tot=0; for(int P=0;P<nblk;P++){ u128 f=cnt[v][blk[P]]; for(int j=7;j<m;j++) if(!(P>>(j-7)&1)) f*=vecs[v][j]-1; tot+=f; } return tot; };
  auto blocks=[&](const Fam&F)->vector<int>{ vector<int> b(nblk); for(int P=0;P<nblk;P++) b[P]=ix[base].at(toB7(F,base,P<<base)); return b; };
  unordered_set<string> seen; bool dedupe = (k0<=7);
  struct Item{vector<int> bU,bV; bool isball;}; vector<Item> coll; int curv=-1;
  auto evalv=[&](int v,const vector<int>&bU,const vector<int>&bV,bool isball){
      u128 a=countF(Fam{},v,bU), b=countF(Fam{},v,bV);
      int c=cmpprod(a,b,bestA[v],bestB[v]);
      if(c>0 || (part==2 && c==0)){ viol++; if(viol<=10){ fprintf(stdout,"VIOLATION vec"); for(int x:vecs[v]) printf(" %d",x); printf(" |A|=%s |B|=%s best=%s*%s ball=%d\n",u2s(a).c_str(),u2s(b).c_str(),u2s(bestA[v]).c_str(),u2s(bestB[v]).c_str(),isball);} }
      if(!isball){ double rat=(double)a*(double)b/((double)bestA[v]*(double)bestB[v]); if(rat>worst){worst=rat; worstv=vecs[v];} }
  };
  auto evalpair=[&](const vector<int>&bU,const vector<int>&bV,bool isball){ for(int v=0;v<NV;v++) evalv(v,bU,bV,isball); };
  long long LIM= getenv("LIMIT_W")? atoll(getenv("LIMIT_W")) : LLONG_MAX;
  auto process=[&](const Fam&W){
    nW++; if(nW>LIM) return;
    Fam U=W; int k=k0; for(int s=2;s<=r;s++){ U=phi(U,k,s); k++; }
    Fam V=dualF(U,m,r);
    if(dualF(V,m,r)!=U){ fprintf(stderr,"NOT CLOSED?!\n"); exit(1);}
    if(dedupe){ string key((char*)U.data(),128); if(!seen.insert(key).second) return; }
    nClosed++;
    if(getenv("CHECK_SHIFT")){ for(int S=0;S<(1<<m);S++) if(getF(U,S)) for(int j=0;j<m;j++) if(S>>j&1) for(int i=0;i<j;i++) if(!(S>>i&1)) if(!getF(U,(S^(1<<j))|(1<<i))){fprintf(stderr,"Phi output not shifted\n"); exit(1);} }
    if(!allRelevant(U,m)) return;
    if(!allRelevant(V,m)){fprintf(stderr,"relevance mismatch\n"); exit(1);}
    int bu=ballRadius(U,m), bv=ballRadius(V,m);
    bool isball = bu>=0 && bv>=0;
    if((bu>=0)!=(bv>=0)){fprintf(stderr,"half ball?!\n"); exit(1);}
    if(isball){ nBall++; if(part==2) return; }
    else nNonBallRel++;
    vector<int> bU=blocks(U), bV=blocks(V);
    if(k0<=7){ coll.push_back({bU,bV,isball}); return; }
    evalpair(bU,bV,isball);
  };
  if(k0<=7){ for(auto&b:bits[k0]) process(fromB7(b,k0));
    for(int v=0;v<NV;v++){ cnt[v]=mkcnt(v); for(auto&it:coll) evalv(v,it.bU,it.bV,it.isball); cnt[v].clear(); cnt[v].shrink_to_fit(); } }
  else if(k0==8){ for(int v=0;v<NV;v++) cnt[v]=mkcnt(v); // stream shifted up-sets on 8 coordinates
    auto&P=bits[7]; int K=P.size(), h=128;
    vector<B7> sh(K); for(int q=0;q<K;q++){B7 b{0,0};for(int S=0;S<h;S++)if(get7(P[q],S))for(int i=0;i<7;i++)if(!(S>>i&1))st7(b,S|1<<i); sh[q]=b;}
    for(int i1=0;i1<K;i1++)for(int i0=0;i0<K;i0++){
      if((P[i0][0]&~P[i1][0])|(P[i0][1]&~P[i1][1]))continue;
      if((sh[i1][0]&~P[i0][0])|(sh[i1][1]&~P[i0][1]))continue;
      Fam W{}; W[0]=P[i0][0];W[1]=P[i0][1];W[2]=P[i1][0];W[3]=P[i1][1]; process(W);
    }
  } else { fprintf(stderr,"m-r+1>8 unsupported\n"); return 1; }
  printf("m=%d r=%d part=%d vectors=%d  W=%lld closed(distinct)=%lld allrel-balls=%lld allrel-nonballs=%lld violations=%lld worst_nonball_ratio=%.9f",m,r,part,NV,nW,nClosed,nBall,nNonBallRel,viol,worst);
  if(!worstv.empty()){printf(" at");for(int x:worstv)printf(" %d",x);} printf("\n");
  return viol?2:0;
}
