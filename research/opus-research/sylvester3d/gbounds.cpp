// Exact two-sided bounds for G(y)=sum_{i,j,k} p_i p_j p_k E|det[y;u_i;u_j;u_k]|, y=(p1,p2,p3,0) on the facet x4=0 of
// the simplex T, u_i uniform on the facet x_i=0 (barycentric rows).   E vol conv(y,X1,X2,X3)/vol T = (27/64) G(y).
// Each facet x_i=0 is cut into K^2 congruent triangles. |det| is convex in each u, so replacing the uniform law
// on a cell by its centroid gives a lower bound, by its three vertices (weights 1/3) an upper bound.
// usage: gbounds K < points     (each line: Y1 Y2 Y3 Den, y=Y/Den);  output: Y1 Y2 Y3 Den num_low den_low num_up den_up scale
// low = num_low/(den_low^3 scale^3), up = num_up/(den_up^3 scale^3).  All arithmetic is on integers.
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std; typedef long long ll; typedef __int128 LL;
static void pr(LL x){ if(x==0){printf("0");return;} char b[64];int n=0;while(x>0){b[n++]='0'+(int)(x%10);x/=10;}while(n)putchar(b[--n]);}
struct P{ll u[4];ll w;int f;};
static vector<P> pts(int K,bool cen){           // coordinates times 3K; weights sum to K^2 (centroids) or 3K^2 (vertices)
  vector<P> r;
  for(int i=0;i<3;i++){int o[3],n=0;for(int a=0;a<4;a++)if(a!=i)o[n++]=a;
    auto add=[&](ll a,ll b,ll c,ll w){P p;p.u[i]=0;p.u[o[0]]=a;p.u[o[1]]=b;p.u[o[2]]=c;p.w=w;p.f=i;r.push_back(p);};
    if(cen){ for(int a=0;a<K;a++)for(int b=0;a+b<K;b++){int c=K-1-a-b;add(3*a+1,3*b+1,3*c+1,1);}
             for(int a=0;a<K-1;a++)for(int b=0;a+b<K-1;b++){int c=K-2-a-b;add(3*a+2,3*b+2,3*c+2,1);} }
    else for(int a=0;a<=K;a++)for(int b=0;a+b<=K;b++){int c=K-a-b;int z=(a==0)+(b==0)+(c==0);
             add(3*a,3*b,3*c,z==0?6:z==1?3:1);} }   // number of cells containing the grid point
  return r;}
int main(int argc,char**argv){
  int K=atoi(argv[1]); ll Y[3],Den;
  while(scanf("%lld %lld %lld %lld",Y,Y+1,Y+2,&Den)==4){
    if(Y[0]+Y[1]+Y[2]!=Den) return 1;
    ll sc=3*K*Den; if((double)sc*sc*sc*6>9e18) return 2;   // |det|<=sc^3, and every partial sum below fits in 64 bits
    LL num[2]; ll dw[2];
    for(int up=0;up<2;up++){
      vector<P> q=pts(K,!up); vector<ll> x,y,z,w;
      for(auto&p:q){ if(!(p.w*Y[p.f]))continue; w.push_back(p.w*Y[p.f]);
        x.push_back(p.u[0]*Den-Y[0]*3*K);y.push_back(p.u[1]*Den-Y[1]*3*K);z.push_back(p.u[2]*Den-Y[2]*3*K);}
      int N=x.size(); LL tot=0;
      for(int i=0;i<N;i++){LL ti=0;for(int j=i+1;j<N;j++){
        ll a=y[i]*z[j]-z[i]*y[j],b=z[i]*x[j]-x[i]*z[j],c=x[i]*y[j]-y[i]*x[j]; LL s=0;
        for(int k=j+1;k<N;k++){ll d=a*x[k]+b*y[k]+c*z[k]; s+=(LL)(d<0?-d:d)*w[k];}
        ti+=s*w[j];}
        tot+=ti*w[i];}
      num[up]=6*tot; dw[up]=(up?3LL:1LL)*K*K*Den;
    }
    printf("%lld %lld %lld %lld ",Y[0],Y[1],Y[2],Den);pr(num[0]);printf(" %lld ",dw[0]);pr(num[1]);printf(" %lld %lld\n",dw[1],sc);fflush(stdout);
  }}
