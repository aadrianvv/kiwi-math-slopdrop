// Independent re-implementation (verification campaign) of the degree-profile exclusion
// for C4-free graphs on n=70 vertices, written from the mathematical derivation, not from
// the bundled source.  Enumerates degree multisets in a different order (descending degrees)
// and applies each necessary condition separately, reporting survivors after each stage.
// Optional flag "all" tests every disjoint threshold pair (a, j>a) and every complementary
// cut a in 0..68 instead of the bundled subset.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
typedef long long ll;
static const int N=70;
int M; bool ALL=false;
ll cnt[6];
int D[N];
static ll C2(ll x){return x*(x-1)/2;}
static ll Bal(ll t,ll x){ll q=x/t,r=x%t;return t*C2(q)+r*q;}
std::vector<int> degs; // degrees other than 8,9 with (d-8)(d-9)<=206
int BUD;
bool stage1(){ // preliminary neighbour-budget test 1
  ll lhs=0,rhs=0;
  for(int d=0;d<N;d++){ if(!D[d])continue;
    if(d<=8) lhs+=(ll)D[d]*d*(9-d); else rhs+=(ll)D[d]*(8*d-(N-1)+(d&1)); }
  return lhs>=rhs;
}
bool stage2(){
  ll lhs=0,rhs=0;
  for(int d=0;d<N;d++){ if(!D[d])continue;
    if(d<=7) lhs+=(ll)D[d]*d*(8-d); if(d>=10) rhs+=(ll)D[d]*(7*d-(N-1)+(d&1)); }
  return lhs>=rhs;
}
bool disjointCut(int a,int j){ // L={d<=a}, H={d>=j}, j>a
  ll l=0,DL=0,s=0,h=0,DH=0,ho=0;
  for(int d=0;d<=a;d++){l+=D[d];DL+=(ll)D[d]*d;s+=(ll)D[d]*d*(a-d);}
  for(int d=j;d<N;d++){h+=D[d];DH+=(ll)D[d]*d;ho+=(ll)D[d]*(d&1);}
  if(l==0||h==0)return true;
  ll e=(ll)a*DH-(ll)(N-1)*h+ho-s; if(e<0)e=0;
  if(e>DH||e>DL||e>l*h)return false;
  if(Bal(h,e)>C2(l))return false;
  if(Bal(l,e)>C2(h))return false;
  return true;
}
bool compCut(int a){
  ll l=0,DL=0,s=0,ho=0;
  for(int d=0;d<=a;d++){l+=D[d];DL+=(ll)D[d]*d;s+=(ll)D[d]*d*(a-d);}
  ll h=N-l,DH=2LL*M-DL; for(int d=a+1;d<N;d++)ho+=(ll)D[d]*(d&1);
  if(l==0||h==0)return true;
  ll lo=(ll)a*DH-(ll)(N-1)*h+ho-s; if(lo<0)lo=0;
  if(DL-2*C2(l)>lo)lo=DL-2*C2(l);
  if(DH-2*C2(h)>lo)lo=DH-2*C2(h);
  ll hi=DH; if(DL<hi)hi=DL; if(l*h<hi)hi=l*h;
  for(ll e=lo;e<=hi;e++){
    if(((DH-e)&1))continue;
    if(Bal(h,DH-e)+Bal(l,e)>C2(h))continue;
    if(Bal(l,DL-e)+Bal(h,e)>C2(l))continue;
    return true;
  }
  return false;
}
void leaf(){
  cnt[0]++;
  if(!stage1())return; cnt[1]++;
  if(!stage2())return; cnt[2]++;
  if(ALL){ for(int a=0;a<N;a++)for(int j=a+1;j<N;j++)if(!disjointCut(a,j))return; }
  else { for(int a=1;a<15;a++){int j0=a+1; if((N-1)/a+1>j0)j0=(N-1)/a+1; for(int j=j0;j<17;j++) if(!disjointCut(a,j))return;} }
  cnt[3]++;
  if(ALL){ for(int a=0;a<N-1;a++) if(!compCut(a))return; }
  else { for(int a=1;a<16;a++) if(!compCut(a))return; }
  cnt[4]++;
}
void rec(size_t i,int used,ll sum,int cost,int odd){
  if(i==degs.size()){
    ll rest=N-used; ll z=2LL*M-sum-8*rest; // number of degree-9 vertices
    if(z<0||z>rest)return;
    if(cost+odd+z>BUD)return;
    D[9]=(int)z; D[8]=(int)(rest-z); leaf(); D[8]=D[9]=0; return;
  }
  int d=degs[i]; int c=(d-8)*(d-9);
  for(int k=0;used+k<=N && cost+k*c+odd+(d&1)*k<=BUD;k++){
    D[d]=k; rec(i+1,used+k,sum+(ll)k*d,cost+k*c,odd+(d&1)*k);
  }
  D[d]=0;
}
int main(int argc,char**argv){
  M=atoi(argv[1]); if(argc>2&&!strcmp(argv[2],"all"))ALL=true;
  // Sum_v sum_{u in N(v)} (d(u)-1) <= (N-1)N - #odd  ==>  sum (d-8)(d-9) + #odd <= (N-1)N - 16*2M + 72N
  BUD=(N-1)*N-16*2*M+72*N;
  for(int d=N-1;d>=0;d--) if(d!=8&&d!=9&&(d-8)*(d-9)<=BUD) degs.push_back(d);
  memset(D,0,sizeof D);
  rec(0,0,0,0,0);
  printf("m=%d budget=%d mode=%s:",M,BUD,ALL?"all-cuts":"bundled-cuts");
  for(int j=0;j<5;j++)printf(" %lld",cnt[j]); printf("\n");
}
