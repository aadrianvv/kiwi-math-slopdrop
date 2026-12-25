// Deep search: Gamma and B are caterpillar skeletons (spine + one side path leaving at every level),
// every edge of Gamma with multiplicity exp(m)>=1, every cell with weight exp(w). mode 0 = both paths (Bernoulli).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
using namespace std; typedef vector<double> V;
int n; struct Sk{ vector<vector<int>> par; vector<vector<vector<int>>> ch; } G,T;
Sk cat(int n,bool side){ Sk s; s.par={{-1}}; for(int k=1;k<=n;k++){ // node0 = spine; node j = side path that left at level j
   vector<int> p={0}; if(side){ for(int j=1;j<k;j++)p.push_back(j); p.push_back(0);} s.par.push_back(p);} 
  s.ch.resize(n+1); for(int k=0;k<n;k++){ s.ch[k].resize(s.par[k].size()); for(int i=0;i<(int)s.par[k+1].size();i++) s.ch[k][s.par[k+1][i]].push_back(i);} return s;}
struct P{vector<V> m,w;};
double eval(const P&p,double*A=0,double*B=0){ vector<V> lam(n+1),W(n+1); lam[0]={1}; V f(n+1,1.0);
  for(int k=1;k<=n;k++){int N=T.par[k].size(); lam[k].resize(N);W[k].resize(N); double s=0; for(auto&c:T.ch[k-1]){double q=0; for(int i:c)q+=exp(p.w[k][i]); if(q<1)q=1; for(int i:c){W[k][i]=exp(p.w[k][i])/q; lam[k][i]=lam[k-1][T.par[k][i]]*W[k][i]; s+=lam[k][i];}} f[k]=1/s;}
  int NT=T.par[n].size(),NG=G.par[n].size(); vector<V> h(NG,V(NT,1.0)); V M(NG,f[n]);
  for(int k=n-1;k>=0;k--){ int g=G.par[k].size(),t=T.par[k].size(); vector<V> h2(g,V(t)); V M2(g);
   for(int u=0;u<g;u++){ double c=0;bool inf=false; for(int d:G.ch[k][u]){ if(p.m[k+1][d]<-0.5)continue; double e=M[d]-f[k]; if(e<=1e-13*f[k])inf=true; else c+=exp(p.m[k+1][d])/e;} if(c==0&&!inf)return 0; M2[u]=f[k]+(inf?0:1/c);
     for(int y=0;y<t;y++){double L=0; for(int d:G.ch[k][u]){ if(p.m[k+1][d]<-0.5)continue; double s=0; for(int z:T.ch[k][y]) s+=W[k+1][z]*h[d][z]; s=min(s,1.0); L+=s>=1?-1e300:exp(p.m[k+1][d])*log1p(-s);} h2[u][y]=-expm1(L);} }
   h.swap(h2);M.swap(M2);} if(A)*A=h[0][0]; if(B)*B=M[0]; return h[0][0]*M[0];}
int main(int c,char**v){ n=atoi(v[1]); int mode=atoi(v[2]),starts=atoi(v[3]); long it=atol(v[4]); mt19937_64 r(atoi(v[5])); uniform_real_distribution<double>U(0,1); normal_distribution<double>N(0,1);
  G=cat(n,mode>0);T=cat(n,mode>0); double best=0;P bp; V all;
  for(int s=0;s<starts;s++){ P p; p.m.resize(n+1);p.w.resize(n+1); double sc=1+4*U(r); int kind=s%3;
   for(int k=1;k<=n;k++){ int g=G.par[k].size(),t=T.par[k].size(); p.m[k].resize(g);p.w[k].resize(t); for(auto&x:p.m[k])x=sc*U(r); for(auto&x:p.w[k])x=-sc*U(r);
     if(mode>0&&kind){ // lock-key start: side of Gamma strong exactly where the side of B is weak
       for(int i=0;i<g;i++) p.m[k][i]= i==0?0.1*U(r): (i==k?0: (kind==1? 3.0:0.5)); for(int i=0;i<t;i++) p.w[k][i]= i==0?log(1-1./(k+1)): i==k?log(1./(k+1)): (kind==1?-3.0:-0.3);} }
   double cur=eval(p),st0=cur; for(long i=0;i<it;i++){ P q=p; double st=3*exp(-6*U(r)); int nc=1+(int)(4*U(r)*U(r));
     for(int j=0;j<nc;j++){int k=1+(int)(U(r)*n); if(U(r)<.5){double&x=q.m[k][(int)(U(r)*G.par[k].size())]; if(mode&&U(r)<.03)x=x<-0.5?3*U(r):-1; else if(x>-0.5)x=min(50.,max(0.,x+N(r)*st));} else {double&x=q.w[k][(int)(U(r)*T.par[k].size())]; x=max(-40.,min(0.,x+N(r)*st));}}
     double e=eval(q); if(e>=cur){cur=e;p.m.swap(q.m);p.w.swap(q.w);} }
   printf("  start %d kind %d: %.4f -> %.5f\n",s,kind,st0,cur); if(cur>best){best=cur;bp=p;} }
  double a,b; eval(bp,&a,&b); printf("depth %d mode %d BEST %.6f P=%.4g 1/cap=%.4g\n",n,mode,best,a,b);
}
