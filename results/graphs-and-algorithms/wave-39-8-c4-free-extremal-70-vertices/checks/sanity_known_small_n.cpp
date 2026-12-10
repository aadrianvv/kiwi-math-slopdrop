// Generalised sanity version of the degree-profile certificate: arbitrary n, centre c with
// average degree in [c,c+1].  Usage: ./gen n m [all]   -> prints survivors per stage.
// Used only to test that the method never excludes an edge count that is known to be attainable.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
typedef long long ll;
int N,M,c; bool ALL=false; ll cnt[6]; int D[400]; std::vector<int> degs; ll BUD;
static ll C2(ll x){return x*(x-1)/2;}
static ll Bal(ll t,ll x){ll q=x/t,r=x%t;return t*C2(q)+r*q;}
bool stage1(){ ll lhs=0,rhs=0; for(int d=0;d<N;d++){ if(!D[d])continue;
  if(d<=c) lhs+=(ll)D[d]*d*(c+1-d); else rhs+=(ll)D[d]*((ll)c*d-(N-1)+(d&1)); } return lhs>=rhs; }
bool stage2(){ ll lhs=0,rhs=0; for(int d=0;d<N;d++){ if(!D[d])continue;
  if(d<=c-1) lhs+=(ll)D[d]*d*(c-d); if(d>=c+2) rhs+=(ll)D[d]*((ll)(c-1)*d-(N-1)+(d&1)); } return lhs>=rhs; }
bool disjointCut(int a,int j){ ll l=0,DL=0,s=0,h=0,DH=0,ho=0;
  for(int d=0;d<=a;d++){l+=D[d];DL+=(ll)D[d]*d;s+=(ll)D[d]*d*(a-d);}
  for(int d=j;d<N;d++){h+=D[d];DH+=(ll)D[d]*d;ho+=(ll)D[d]*(d&1);}
  if(l==0||h==0)return true;
  ll e=(ll)a*DH-(ll)(N-1)*h+ho-s; if(e<0)e=0;
  if(e>DH||e>DL||e>l*h)return false; if(Bal(h,e)>C2(l))return false; if(Bal(l,e)>C2(h))return false; return true; }
bool compCut(int a){ ll l=0,DL=0,s=0,ho=0;
  for(int d=0;d<=a;d++){l+=D[d];DL+=(ll)D[d]*d;s+=(ll)D[d]*d*(a-d);}
  ll h=N-l,DH=2LL*M-DL; for(int d=a+1;d<N;d++)ho+=(ll)D[d]*(d&1);
  if(l==0||h==0)return true;
  ll lo=(ll)a*DH-(ll)(N-1)*h+ho-s; if(lo<0)lo=0; if(DL-2*C2(l)>lo)lo=DL-2*C2(l); if(DH-2*C2(h)>lo)lo=DH-2*C2(h);
  ll hi=DH; if(DL<hi)hi=DL; if(l*h<hi)hi=l*h;
  for(ll e=lo;e<=hi;e++){ if((DH-e)&1)continue; if(Bal(h,DH-e)+Bal(l,e)>C2(h))continue; if(Bal(l,DL-e)+Bal(h,e)>C2(l))continue; return true;}
  return false; }
void leaf(){ cnt[0]++; if(!stage1())return; cnt[1]++; if(!stage2())return; cnt[2]++;
  for(int a=0;a<N;a++)for(int j=a+1;j<N;j++)if(!disjointCut(a,j))return; cnt[3]++;
  for(int a=0;a<N-1;a++) if(!compCut(a))return; cnt[4]++; }
void rec(size_t i,int used,ll sum,ll cost,ll odd){
  if(i==degs.size()){ ll rest=N-used; ll z=2LL*M-sum-(ll)c*rest; if(z<0||z>rest)return;
    ll oddz=odd+((c+1)&1)*z+(c&1)*(rest-z); if(cost+oddz>BUD)return;
    D[c+1]=(int)z; D[c]=(int)(rest-z); leaf(); D[c]=D[c+1]=0; return; }
  int d=degs[i]; ll cc=(ll)(d-c)*(d-c-1);
  for(int k=0;used+k<=N && cost+k*cc<=BUD;k++){ D[d]=k; rec(i+1,used+k,sum+(ll)k*d,cost+k*cc,odd+(d&1)*k);} D[d]=0; }
int main(int argc,char**argv){ N=atoi(argv[1]); M=atoi(argv[2]); c=(2*M)/N;
  BUD=(ll)(N-1)*N-2LL*c*2*M+(ll)c*(c+1)*N;
  if(BUD<0){printf("n=%d m=%d excluded by budget\n",N,M);return 0;}
  for(int d=N-1;d>=0;d--) if(d!=c&&d!=c+1&&(ll)(d-c)*(d-c-1)<=BUD) degs.push_back(d);
  rec(0,0,0,0,0);
  printf("n=%d m=%d c=%d budget=%lld:",N,M,c,BUD); for(int j=0;j<5;j++)printf(" %lld",cnt[j]); printf("\n"); }
