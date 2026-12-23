// Certified upper bound for J = exp(2 eps) * mean over |t|=1 of Omega(t),
// Omega = ( prod_{1<=i<M}|x_i|^M / prod_{0<=i<j<M}|x_i-x_j| )^(4/(M(M+1))),  x_0=-1, x_{i+1}=exp(t x_i)-1.
// Also certifies x_i != x_j and x_i != 0 on |t|=1 for i<j<M.  Same ball arithmetic and assumptions as verify.cpp.
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <vector>
using namespace std;
static const double E=1e-14; static double TAU; static int M; static long arcs=0; static double tot=0,cov=0,mind=1e9;
static void run(long i,int d){
  if(d>45){printf("depth exceeded\n");exit(1);}
  double h=ldexp(1.0,-d), th=M_PI*((i+0.5)*h), len=M_PI*h, del=0.5*len*(1+E)+4e-15, c=cos(th), s=sin(th);
  vector<double> X(M),Y(M),R(M); X[0]=-1;Y[0]=0;R[0]=0; bool good=true;
  for(int n=1;n<M&&good;n++){ double mx=X[n-1],my=Y[n-1],r=R[n-1],am=hypot(mx,my);
    double fx=c*mx-s*my, fy=c*my+s*mx, fr=(r+del*(am+r))*(1+E)+E*am, ex=exp(fx), q=sin(0.5*fy);
    X[n]=expm1(fx)*cos(fy)-2*q*q; Y[n]=ex*sin(fy); R[n]=ex*expm1(fr)*(1+E)+E*(ex+1)*(1+fabs(fy));
    if(!(R[n]<=TAU*hypot(X[n],Y[n])))good=false; }
  double L=0;
  for(int a=0;a<M&&good;a++){ if(a)L+=M*log(hypot(X[a],Y[a])*(1+E)+R[a]);
    for(int b=0;b<a;b++){ double D=hypot(X[a]-X[b],Y[a]-Y[b]), rr=R[a]+R[b]+E*(fabs(X[a])+fabs(Y[a])+fabs(X[b])+fabs(Y[b]));
      if(!(rr<=TAU*D)){good=false;break;} double lo=D*(1-E)-rr; if(lo<mind)mind=lo; L-=log(lo);} }
  if(!good){run(2*i,d+1);run(2*i+1,d+1);return;}
  arcs++; cov+=len; tot+=len*exp(4*L/(M*(M+1.0)));
}
int main(int c,char**v){ M=c>1?atoi(v[1]):40; TAU=c>2?atof(v[2]):0.05;
  for(long i=0;i<1024;i++)run(i,10);
  double N=M+1, eps=log((N+1)/(N-1))+2/(N-1)*log((N+1)/2), I=tot/M_PI+1e-6, J=exp(2*eps)*I+1e-6;
  double h[9]={1,-1./2,-1./3,-1./24,-7./60,59./720,-53./420,423./4480,-10147./181440},K=0; for(double x:h)K+=x*x;
  printf("M=%d arcs=%ld coverage error %.1e min|x_i-x_j|>=%.3e mean(Omega)<=%.5f eps=%.5f J<=%.5f\n",M,arcs,cov-M_PI,mind,I,eps,J);
  printf("sum_{m<=8} h_m^2 = %.5f ; for m>=9: h_m^2 <= %.5f  %s\n",K,J-K,(J-K<1&&fabs(cov-M_PI)<1e-9)?"PASSED":"FAILED"); }
