// Hill-climb max of  R = P(Gamma;B) * min_nu E_f(nu) = P/cap_f  on skeleton trees.
// Gamma: complete g-ary skeleton of depth n, edge multiplicity m_c >= 1 (or edge absent).
// B: complete t-ary skeleton of cells; w(y') = prob. of the label cell, sum over siblings <= 1.
// labels uniform on [0,1]; pi_k B is a union of cells of total mass Lam_k ; f(k)=1/Lam_k.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
using namespace std; typedef vector<double> V;
int n,g,t; vector<int> G,T; // sizes per level
struct P{ vector<V> m,w; }; // m[k][c] log multiplicity (<-0.5 : absent), w[k][y] log raw weight; w also slack s
double eval(const P&p,double*Pr=0,double*Mm=0){
  vector<V> lam(n+1),W(n+1); lam[0]={1}; V f(n+1); f[0]=1;
  for(int k=1;k<=n;k++){ lam[k].resize(T[k]); W[k].resize(T[k]); double s=0;
    for(int a=0;a<T[k-1];a++){ double q=0; for(int j=0;j<t;j++) q+=exp(p.w[k][a*t+j]);
      double z=q>1?q:1; for(int j=0;j<t;j++){W[k][a*t+j]=exp(p.w[k][a*t+j])/z; lam[k][a*t+j]=lam[k-1][a]*W[k][a*t+j]; s+=lam[k][a*t+j];}}
    f[k]=1/s; }
  V h(G[n]*T[n],1.0), M(G[n],f[n]);
  for(int k=n-1;k>=0;k--){ V h2(G[k]*T[k]), M2(G[k]);
    for(int u=0;u<G[k];u++){ double c=0; bool inf=false;
      for(int i=0;i<g;i++){int d=u*g+i; if(p.m[k+1][d]<-0.5&&i>0)continue; double mu=exp(max(0.0,p.m[k+1][d])); double e=M[d]-f[k]; if(e<=1e-15*f[k]) inf=true; else c+=mu/e;}
      M2[u]=f[k]+(inf?0:1/c);
      for(int y=0;y<T[k];y++){ double L=0; for(int i=0;i<g;i++){int d=u*g+i; if(p.m[k+1][d]<-0.5&&i>0)continue; double s=0; for(int j=0;j<t;j++) s+=W[k+1][y*t+j]*h[d*T[k+1]+y*t+j];
          s=min(s,1.0); L+= s>=1? -1e300: exp(max(0.0,p.m[k+1][d]))*log1p(-s);} h2[u*T[k]+y]=-expm1(L);} }
    h.swap(h2); M.swap(M2);}
  if(Pr)*Pr=h[0]; if(Mm)*Mm=M[0]; return h[0]*M[0]; }
int main(int c,char**v){ n=atoi(v[1]); g=atoi(v[2]); t=atoi(v[3]); int starts=atoi(v[4]); long it=atol(v[5]); int seed=atoi(v[6]);
  mt19937_64 r(seed); uniform_real_distribution<double>U(0,1); normal_distribution<double>N(0,1);
  G={1};T={1}; for(int k=1;k<=n;k++){G.push_back(G.back()*g);T.push_back(T.back()*t);}
  double best=0; P bp;
  for(int s=0;s<starts;s++){ P p; p.m.resize(n+1);p.w.resize(n+1); double sc=1+6*U(r);
    for(int k=1;k<=n;k++){p.m[k].resize(G[k]);p.w[k].resize(T[k]); for(auto&x:p.m[k])x=U(r)<.2?-1:sc*U(r); for(auto&x:p.w[k])x=-sc*U(r);}
    double cur=eval(p); 
    for(long i=0;i<it;i++){ P q=p; double st=exp(-5*U(r))*3; int nc=1+(U(r)<.5)*(int)(4*U(r));
      double shift=N(r)*st; int lev=1+(int)(U(r)*n);
      if(U(r)<.1){ for(auto&x:q.m[lev]) if(x>-0.5) x=max(0.0,x+shift);} else if(U(r)<.1){for(auto&x:q.w[lev]) x=min(0.0,x+shift);} else
      for(int j=0;j<nc;j++){ int k=1+(int)(U(r)*n); if(U(r)<.5){double&x=q.m[k][(int)(U(r)*G[k])]; if(U(r)<.05) x=(x<-0.5?U(r)*3:-1); else if(x>-0.5) x=min(60.,max(0.0,x+N(r)*st));}
        else {double&x=q.w[k][(int)(U(r)*T[k])]; x=max(-40.,min(0.0,x+N(r)*st));}}
      double e=eval(q); if(e>=cur){cur=e;p=q;} }
    if(cur>best){best=cur;bp=p; double a,b; eval(p,&a,&b); printf("n=%d g=%d t=%d start %d ratio %.6f P=%.4g minE=%.4g\n",n,g,t,s,cur,a,b); fflush(stdout);} }
  for(int k=1;k<=n;k++){ printf("L%d logm:",k); for(double x:bp.m[k])printf(" %.2f",x); printf(" | logw:"); for(double x:bp.w[k])printf(" %.2f",x); puts("");}
}
