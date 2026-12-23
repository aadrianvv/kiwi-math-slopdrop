// Certified check: for 2<=n<=N every Taylor coefficient of x_n(t)=phi_t^n(-1) other than that of t^n
// has modulus < 1.  Ball arithmetic (double midpoint + radius) on adaptive arcs of |t|=1.
// Assumption: IEEE double arithmetic; libm exp/expm1/sin/cos relative error < 1e-15 (glibc: about 1 ulp).
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;
static int N; static double TAU;
static vector<double> S2,SR,C,W;   // integrals over [0,pi]: sup|x|^2, radius, Re(x t^-(2n+1)), arc length covered
static double maxr=0; static long arcs=0;
static const double E=1e-14;       // generous relative rounding allowance
// arc [i/2^d,(i+1)/2^d]*pi ; contributes only for n>=n0
static void run(long i,int d,int n0){
  double h=ldexp(1.0,-d), th=M_PI*((i+0.5)*h), len=M_PI*h, del=0.5*len*(1+E)+1e-15*4; // |t-tc|<=half arc length
  double c=cos(th),s=sin(th), mx=-1,my=0,r=0;
  for(int n=1;n<=N;n++){
    double am=hypot(mx,my);
    double fx=c*mx-s*my, fy=c*my+s*mx;                 // t*x
    double fr=(r+del*(am+r))*(1+E)+E*am;
    double ex=exp(fx), sn=sin(fy), cs=cos(fy);
    double q=sin(0.5*fy);
    mx=expm1(fx)*cs-2*q*q; my=ex*sn;                    // e^f-1
    r=ex*expm1(fr)*(1+E)+E*(ex+1)*(1+fabs(fy));
    if(!(r<=TAU)&&n>=n0){ // split; the children take over from this n on
      if(d>50){printf("depth\n");exit(1);}
      run(2*i,d+1,n);run(2*i+1,d+1,n);return; }
    if(n>=n0){
      double a=hypot(mx,my)*(1+E)+r; S2[n]+=len*a*a; SR[n]+=len*r; W[n]+=len;
      double k=2.0*n+1, u=0.5*k*len, sinc=u<1e-4?1-u*u/6:sin(u)/u;
      double ph=remainder(k*th,2*M_PI);                // phase error covered by the 1e-6 slack in main
      C[n]+=len*sinc*(mx*cos(ph)+my*sin(ph));
      if(n==N)arcs++;
    }}}
int main(int argc,char**argv){N=argc>1?atoi(argv[1]):200;TAU=argc>2?atof(argv[2]):0.03;
  S2.assign(N+1,0);SR=C=W=S2; int d0=10; for(long i=0;i<(1L<<d0);i++)run(i,d0,1);
  // h_m, 0<=m<=8 : a_{n,n+m}=-h_m for m<=n (exact values)
  double h[9]={1,-1./2,-1./3,-1./24,-7./60,59./720,-53./420,423./4480,-10147./181440};
  double worst=0;int wn=0;double wL=0,wc=9,wC=0;bool ok=true;
  for(int n=2;n<=N;n++){
    double L2=S2[n]/M_PI+1e-6, er=SR[n]/M_PI+1e-6, a=C[n]/M_PI, K=0;
    if(fabs(W[n]-M_PI)>1e-9)ok=false;
    for(int m=0;m<=min(n-1,8);m++)K+=h[m]*h[m];      // indices n..2n-1, distinct from 2n+1
    double lo=max(0.,fabs(a)-er), hi=fabs(a)+er; double rest=L2-K-lo*lo; // bound for |a_k|^2, all other k
    if(!(rest<1&&hi<1)){ok=false;printf("FAIL n=%d L2<=%f a=%f+-%f rest=%f\n",n,L2,a,er,rest);}
    if(rest>worst){worst=rest;wn=n;} wL=max(wL,L2); wc=min(wc,fabs(a)); wC=max(wC,hi);
    if(n<=6||n%(N/10)==0)printf("n=%d  ||x_n||^2<=%.5f  a_{n,2n+1}=%.5f +- %.5f  other |a_k|^2<=%.5f\n",n,L2,a,er,rest);}
  printf("arcs %ld  N=%d  max ||x_n||^2 bound %.5f  |a_{2n+1}| in [%.4f,%.4f]  worst rest %.5f at n=%d\n%s\n",arcs,N,wL,wc,wC,worst,wn,ok?"ALL CHECKS PASSED":"FAILED");}
