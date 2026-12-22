// Independent enumeration, stage 1.  Shares no code or parametrisation with ../octagon.
// Octagon: p_k = z + C_k u + S_k w, (C_k,S_k) = sqrt2*(cos k pi/4, sin k pi/4) in Z[sqrt2].  Homogeneous unknowns X=(t,z,u,w) in K^7.
// "p_k on the line of edge f" is one homogeneous linear equation.  An octagon on J with p_k on edge f_k gives X != 0
// (t=1) with all eight equations true, so the 8x7 matrix over Z[sqrt2] has rank <= 6, hence rank <= 6 after the ring
// homomorphism Z[sqrt2] -> F_P, P = 2^61-1, sqrt2 -> 2^31 (2^62 = 2 mod P).  We list ALL (f_0..f_7) with rank <= 6 mod P.
// No range test, no symmetry reduction, no use of segments.  Leaves with an edge used >2 times are only counted.
// Input: m, then m vertices as  x_a x_b y_a y_b  (x = x_a + x_b sqrt2).  Output: surviving assignments on stdout.
#include <cstdio>
#include <cstdint>
#include <vector>
#include <array>
using namespace std; typedef uint64_t u; typedef unsigned __int128 U;
const u P=(1ULL<<61)-1, R2=1ULL<<31;
static inline u red(U x){ u a=(u)(x&P)+(u)(x>>61); a=(a&P)+(a>>61); return a>=P?a-P:a; }
static inline u mul(u a,u b){return red((U)a*b);}
static inline u add(u a,u b){a+=b;return a>=P?a-P:a;}
static inline u sub(u a,u b){return a>=b?a-b:a+P-b;}
u emb(long a,long b){ u x=a<0?P-(u)(-a):a, y=b<0?P-(u)(-b):b; return add(x,mul(y,R2)); }
int m; u C[8],S[8]; vector<array<u,3>> L;   // line f: L0 t + L1 x + L2 y = 0
typedef array<u,7> V; int f[8]; long nodes[9], leaves=0, rep=0, dimc[8];
static inline void pt(const V&X,int k,u*q){ q[0]=X[0]; for(int c=0;c<2;c++) q[1+c]=red((U)C[k]*X[3+c]+(U)S[k]*X[5+c]+X[1+c]); }
static inline u ev(const array<u,3>&l,const u*q){ return red((U)l[0]*q[0]+(U)l[1]*q[1]+(U)l[2]*q[2]); }
void rec(int k,const V*K,int r){
  nodes[k]++;
  if(k==8){ leaves++; int cnt[64]={0},b=0; for(int i=0;i<8;i++) if(++cnt[f[i]]>2) b=1;
    if(b){rep++;return;} dimc[r]++; for(int i=0;i<8;i++) printf("%d ",f[i]); printf("%d\n",r); return; }
  u q[7][3]; for(int i=0;i<r;i++) pt(K[i],k,q[i]);
  for(int g=0;g<m;g++){ f[k]=g; u v[7]; int pv=-1; for(int i=0;i<r;i++){v[i]=ev(L[g],q[i]); if(v[i]) pv=i;}
    if(pv<0){ rec(k+1,K,r); continue; }
    if(r==1) continue;                       // kernel becomes zero: rank 7, impossible
    V N[7]; int n=0; for(int i=0;i<r;i++) if(i!=pv){ u nv=sub(0,v[i]); for(int c=0;c<7;c++) N[n][c]=red((U)K[i][c]*v[pv]+(U)K[pv][c]*nv); n++; }
    rec(k+1,N,n); }
}
int main(){ if(scanf("%d",&m)!=1||m>64) return 1; vector<array<u,2>> v(m);
  for(auto&p:v){ long a,b,c,d; if(scanf("%ld%ld%ld%ld",&a,&b,&c,&d)!=4) return 1; p={emb(a,b),emb(c,d)}; }
  for(int i=0;i<m;i++){ auto a=v[i],b=v[(i+1)%m]; L.push_back({sub(mul(a[0],b[1]),mul(a[1],b[0])),sub(a[1],b[1]),sub(b[0],a[0])}); }
  u o=1,z=0,r=R2,no=P-1,nr=P-R2; u c[8]={r,o,z,no,nr,no,z,o},s[8]={z,o,r,o,z,no,nr,no}; for(int i=0;i<8;i++){C[i]=c[i];S[i]=s[i];}
  V K[7]; for(int i=0;i<7;i++) for(int j=0;j<7;j++) K[i][j]=i==j;
  rec(0,K,7);
  fprintf(stderr,"nodes per depth:"); for(int i=0;i<9;i++) fprintf(stderr," %ld",nodes[i]);
  fprintf(stderr,"\nassignments of rank<=6: %ld; with an edge used 3+ times: %ld; written: %ld; by kernel dim:",leaves,rep,leaves-rep);
  for(int i=1;i<8;i++) fprintf(stderr," %d:%ld",i,dimc[i]); fprintf(stderr,"\n"); }
