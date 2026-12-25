// tilt.cpp: (A) under P: variance and normalised kurtosis of N; how much of N is a function of W_s
// (correlation of two copies sharing w=W_s) with and without buffer; (B) under the tilt Q of Section 4:
// N/Delta against 2 s a I_s and log D/Lambda against E + s a^2 I_s/2.   usage: tilt A|B delta steps reps seed eta
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <random>
#include <cstdint>
struct R{uint64_t s[2];double sp;bool h=false;R(uint64_t x){s[0]=x*0x9E3779B97F4A7C15ULL+1;s[1]=x^0xD1B54A32D192ED03ULL;for(int i=0;i<50;i++)n();}
uint64_t n(){uint64_t a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
double u(){return (n()>>11)*(1.0/9007199254740992.0);}
double g(){if(h){h=false;return sp;}double x,y,q;do{x=2*u()-1;y=2*u()-1;q=x*x+y*y;}while(q>=1||q==0);q=std::sqrt(-2*std::log(q)/q);sp=y*q;h=true;return x*q;}};
static inline double sg(double x){return x>0?1:-1;}
int main(int c,char**v){char M=v[1][0];double d=atof(v[2]);long m=atol(v[3]);int reps=atoi(v[4]);R r(atol(v[5]));double eta=atof(v[6]);
 double L=std::log(1/d),rho=std::sqrt(d*L),D=std::pow(d,.25)*std::pow(L,.75),tau=std::pow(d,1-eta),dt=1.0/m,q=std::sqrt(dt),qz=std::sqrt(d*dt),qt=std::sqrt(tau*dt);
 if(M=='A'){ double S2=0,B=0,Z2=0,Z4=0,C0=0,C1=0,V1=0;int k=0;
  for(int i=0;i<reps;i++){double w=0,z=0,z2=0,b1=0,b2=0,y1=0,y2=0,N=0,N2=0,A1=0,A2=0,br=0;
   for(long j=0;j<m;j++){double dw=q*r.g(),dz=qz*r.g(),e2=qz*r.g(),db1=qt*r.g(),db2=qt*r.g(),e3=qz*r.g(),e4=qz*r.g();
    double k1=sg(w+z)-sg(w); N+=k1*dw; br+=k1*k1*dt; N2+=(sg(w+z2)-sg(w))*dw;           // two increments from the same line
    double X=w+b1,Y=w+b2; A1+=(sg(X+y1)-sg(X))*(dw+db1); A2+=(sg(Y+y2)-sg(Y))*(dw+db2); // with buffer, same w
    w+=dw;z+=dz;z2+=e2;b1+=db1;b2+=db2;y1+=e3;y2+=e4;}
   S2+=N*N;B+=br;C0+=N*N2;C1+=A1*A2;V1+=(A1*A1+A2*A2)/2; if(br>.1*std::sqrt(d)){double x=N/std::sqrt(br);Z2+=x*x;Z4+=x*x*x*x;k++;}}
  printf("A delta %g: Var N/sqrt(d) %.4f (4/pi=%.4f) bracket/sqrt(d) %.4f; normalised var %.3f kurtosis %.3f; corr of N given same line: no buffer %.3f, buffer tau/delta=%.1f: %.3f\n",d,S2/reps/std::sqrt(d),4/M_PI,B/reps/std::sqrt(d),Z2/k,(Z4/k)/(Z2/k)/(Z2/k),C0/S2,tau/d,C1/V1);
 } else { double a=1,s=1,cc=std::sqrt(2.0),E=cc*cc/6,lam=a*std::pow(d,-.25)*std::pow(L,.25);
  double e1=0,e2=0,f1=0,f2=0,mI=0,mI2=0;
  for(int i=0;i<reps;i++){double w=0,z=0,b=0,N=0,lD=0,I=0;
   for(long j=0;j<m;j++){double t=j*dt,f=cc*(t-t*t/2),fp=cc*(1-t),X=w+b;bool in=X<=0&&X>-rho*f;
    double bw=q*r.g(),dw=bw+(in?s*lam*dt:0),db=qt*r.g(),dz=rho*fp*dt+qz*r.g();
    N+=(sg(X+z)-sg(X))*(dw+db); lD+=(in?lam*dw-.5*s*lam*lam*dt:0)+rho/d*fp*dz-rho*rho/2/d*fp*fp*dt;
    double wn=w+dw; if(sg(wn)!=sg(w)) I+=f*2*std::fabs(wn)/s; w=wn;b+=db;z+=dz;}
   double x=N/D-2*s*a*I,y=lD/L-E-.5*s*a*a*I; e1+=x;e2+=x*x;f1+=y;f2+=y*y;mI+=I;mI2+=I*I;}
  e1/=reps;f1/=reps;mI/=reps;
  printf("B delta %g: mean I_s %.3f sd %.3f; N/Delta-2saI: mean %.3f sd %.3f; logD/Lambda-(E+sa^2I/2): mean %.3f sd %.3f   (1/sqrt(Lambda)=%.3f)\n",d,mI,std::sqrt(mI2/reps-mI*mI),e1,std::sqrt(e2/reps-e1*e1),f1,std::sqrt(f2/reps-f1*f1),1/std::sqrt(L));}
}
