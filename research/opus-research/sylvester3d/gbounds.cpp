// Exact two-sided bounds for g(y)=E vol conv(y,X1,X2,X3)/vol T, y in the facet x4=0 of the simplex T.
// g(y) = (27/64) sum_{i,j,k} p_i p_j p_k E|det[y;u_i;u_j;u_k]|, u_i uniform on the facet x_i=0, p=y.
// Each facet x_i=0 is cut into K^2 equal triangles.  |det| is convex in each u, so replacing the uniform
// law on a cell by its centroid gives a lower bound, by its three vertices (1/3 each) an upper bound.
// All arithmetic is on integers.   Output: Y1 Y2 Y3 numLow denLow numUp denUp for E|det| part.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
using namespace std; typedef long long ll; typedef __int128 LL;
static void pr(LL x){ if(x==0){printf("0");return;} char b[64];int n=0;while(x>0){b[n++]='0'+(int)(x%10);x/=10;}while(n)putchar(b[--n]);}
struct P{ll u[4];ll w;};
static vector<P> pts(int K,bool cen){ // on each facet i, coordinates scaled by 3K, weights summing to K^2 or 3K^2
  vector<P> r;
  for(int i=0;i<3;i++){int o[3],n=0;for(int a=0;a<4;a++)if(a!=i)o[n++]=a;
    auto add=[&](ll a,ll b,ll c,ll w){P p;p.u[i]=0;p.u[o[0]]=a;p.u[o[1]]=b;p.u[o[2]]=c;p.w=w*1000+i;r.push_back(p);};
    if(cen){ for(int a=0;a<K;a++)for(int b=0;a+b<K;b++){int c=K-1-a-b;add(3*a+1,3*b+1,3*c+1,1);}
             for(int a=0;a<K-1;a++)for(int b=0;a+b<K-1;b++){int c=K-2-a-b;add(3*a+2,3*b+2,3*c+2,1);} }
    else for(int a=0;a<=K;a++)for(int b=0;a+b<=K;b++){int c=K-a-b;int z=(a==0)+(b==0)+(c==0);
             add(3*a,3*b,3*c,z==0?6:z==1?3:1);} }
  return r;}
int main(int argc,char**argv){
  int K=atoi(argv[1]); if(K<2||K>26)return 1;
  for(int ray=0;ray<2;ray++)for(int m=0;m<=16;m++){
    // ray 0: c+(m/16)(e-c), e=(1/2,1/2,0);  ray 1: c+(m/16)(v-c), v=(1,0,0);  y=Y/96
    ll Y[3]; if(ray==0){Y[0]=Y[1]=32+m;Y[2]=32-2*m;} else {Y[0]=32+4*m;Y[1]=Y[2]=32-2*m;}
    LL num[2]; ll Kw[2];
    for(int up=0;up<2;up++){
      vector<P> q=pts(K,!up); int N=0; vector<int> X,Yy,Z; vector<ll> W;
      vector<array<ll,3>> v;
      for(auto&p:q){int f=p.w%1000;ll w=p.w/1000*Y[f]; if(!w)continue;
        v.push_back({p.u[0]*96-Y[0]*3*K,p.u[1]*96-Y[1]*3*K,p.u[2]*96-Y[2]*3*K});W.push_back(w);N++;}
      vector<double> x(N),y(N),z(N),w(N); for(int i=0;i<N;i++){x[i]=v[i][0];y[i]=v[i][1];z[i]=v[i][2];w[i]=W[i];}
      LL tot=0;
      for(int i=0;i<N;i++){LL ti=0;for(int j=i+1;j<N;j++){
        double a=y[i]*z[j]-z[i]*y[j],b=z[i]*x[j]-x[i]*z[j],c=x[i]*y[j]-y[i]*x[j];
        // integers: true volume ratio <=1, so |det|<=(288K)^3; a block of 32 terms with w<=576 is < 2^53 for K<=26
        double s=0; ll S=0; int k=j+1;
        while(k<N){int e=k+32<N?k+32:N; s=0; for(;k<e;k++)s+=w[k]*__builtin_fabs(a*x[k]+b*y[k]+c*z[k]); S+=(ll)s;}
        ti+=(LL)S*W[j];}
        tot+=ti*W[i];}
      num[up]=tot*6; Kw[up]=(up?3LL:1LL)*K*K*96;
    }
    printf("%d %d %lld %lld %lld ",ray,m,Y[0],Y[1],Y[2]); pr(num[0]);printf(" %lld ",Kw[0]);pr(num[1]);printf(" %lld %d\n",Kw[1],288*K);fflush(stdout);
  }}
