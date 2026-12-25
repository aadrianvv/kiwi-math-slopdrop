// Verification of the two-variable inequalities used in the lemmas (interval arithmetic, ia.h)
#include "ia.h"
#include <vector>
#include <cstdlib>
#include <algorithm>
static I ff(I a){return I((I(a.a)-isin(I(a.a))).a,(I(a.b)-isin(I(a.b))).b);} // increasing
static const I SQ3(1.7320508075688772,1.7320508075688774);
static long cnt; static double worst;
template<class F> bool rec(F f,double a,double b,double c,double d,int dep){ // f(box) returns lower bound (or INFINITY if box irrelevant)
  cnt++; double v=f(I(a,b),I(c,d)); if(v>0){worst=std::min(worst,v);return true;} if(dep==0){printf("  FAIL box [%.6g,%.6g]x[%.6g,%.6g] val %.3g\n",a,b,c,d,v);return false;}
  if(b-a>=d-c){double m=(a+b)/2;return rec(f,a,m,c,d,dep-1)&&rec(f,m,b,c,d,dep-1);} double m=(c+d)/2;return rec(f,a,b,c,m,dep-1)&&rec(f,a,b,m,d,dep-1);}
template<class F> bool run(const char*nm,F f,double a,double b,double c,double d,int dep=40){cnt=0;worst=1e9;bool ok=rec(f,a,b,c,d,dep);printf("%s: %s, boxes %ld, smallest certified lower bound %.4g\n",nm,ok?"VERIFIED":"NOT VERIFIED",cnt,worst);fflush(stdout);return ok;}
static const double KAP=0.43;
// ---- near-strip, case 1: V(t)=f(a3)+f(a2)-f(o)-f(b), derivative in t. omega in x, t in y
static double case1(I w,I t){ I s=isqrt(I(1)+sqr(t)); I x=t*(s-t); I xp=(s-t)+t*(t/s-I(1)); // x=t(sqrt(1+t^2)-t)
  I c3=w/(I(1)-x), q=I(1)+sqr(t); I c2=w+I(2*KAP)*t/q; if(c3.b>=1||c2.b>=1)return -1; I a3=iacos(c3),a2=iacos(c2);
  I d3=-(w*xp/sqr(I(1)-x))/isqrt(I(1)-sqr(c3)); I d2=-(I(2*KAP)*(I(1)-sqr(t))/sqr(q))/isqrt(I(1)-sqr(c2));
  I o=(a2+a3)/I(2)-iatan(t); if(o.a<=0)return -1; I od=(d2+d3)/I(2)-I(1)/q;
  I V=(I(1)-c3)*d3+(I(1)-c2)*d2-(I(1)-icos(o))*od; return V.a;}
// ---- near-strip, case 2. X = upper bound for t1 t2. mode 0: X=t^2 and derivative; mode 1: direct value
static double T1M(double wb){return wb<=0.16?wb:0.04;}
static double case2(I w,I t,bool der){ if((I(t.a)*I(2*KAP)).a>=w.b) return INFINITY; if(w.a<0.16&&w.b>0.16&&w.b-w.a>1e-9){} 
  double m1=(w.b<=0.16)?w.b:(w.a>=0.16?0.04:0.16); I q=I(1)+sqr(t); I c1=w+I(2)*(I(1-KAP)-w*t/I(2))*t/q; 
  I X=der?sqr(t):t*I(std::min(m1,t.b)); if(!der){X=I(0,X.b);} I c3=w/(I(1)-(der?X:I(X.b))); if(c3.b>=1||c1.b>=1)return -1; I a1=iacos(c1),a3=iacos(c3),b=iacos(w); I at=iatan(t);
  I o=(a1+a3)/I(2)-at, o2=(a1+a3-PI_)/I(2)+at;
  if(!der){ I V=ff(a3)+ff(a1)-ff(pos(o))-ff(b)-ff(pos(o2)); return V.a; }
  if(o.a<=0)return -1; I d1=-( I(2)*(I(1-KAP)*(I(1)-sqr(t))-w*t)/sqr(q) )/isqrt(I(1)-sqr(c1)); // d/dt[2(K t - w t^2/2)/(1+t^2)] = 2(K(1-t^2)-w t)/(1+t^2)^2
  I d3=-(w*I(2)*t/sqr(I(1)-X))/isqrt(I(1)-sqr(c3)); I od=(d1+d3)/I(2)-I(1)/q, od2=(d1+d3)/I(2)+I(1)/q;
  I g2=(I(1)-icos(pos(o2)))*imax(od2,I(0)); I V=(I(1)-c3)*d3+(I(1)-c1)*d1-(I(1)-icos(o))*od-g2; return V.a;}
// ---- near-isosceles lemma: sides (b,1-eta,1), b in x, eta in y
static I chi(I a){return isin(a)*(I(1)-isin(a))/icos(a);}
static double TH=0.03,GA=1.0,ETA=0.03;
static double niso(I b,I e,int part){ // c chosen from b
  if((I(1)-e).b<b.a) return INFINITY; I C=sqr(b)/(I(4)-I(2)*b-sqr(b))+I(TH)+I(GA)*e; I be=b-C*e; I CP=C+I(GA)*e;
  if(part==0){ // derivative in eta of D=(b^2-e^2)(2-b-e)(2+be)-be^2(2-be)(2+b-e)
    I A=sqr(b)-sqr(e),B=I(2)-b-e,G=I(2)+be,H=sqr(be),J=I(2)-be,K=I(2)+b-e;
    I d=-(I(2)*e*B*G)-A*G-A*B*CP+I(2)*be*CP*J*K-H*CP*K+H*J; return d.a; }
  I l2=I(1)-e; I c1=(sqr(l2)+I(1)-sqr(b))/(I(2)*l2), c2=(sqr(b)+I(1)-sqr(l2))/(I(2)*b), c3=(sqr(b)+sqr(l2)-I(1))/(I(2)*b*l2);
  c1=I(c1.a,std::min(1.0,c1.b)); if(c3.a<=0)return -1; I a1=iacos(c1),a2=iacos(c2),a3=iacos(c3); I E1=b*(c2+c3),E2=l2*(c1+c3); I cm=imax(chi(a1),imax(chi(a2),chi(a3)));
  I Ip=I(1)/(I(1)/I(be.a)-I(2)/(I(4)-sqr(I(be.a))));
  if(part==1){ I v=(I(1)-C)+(Ip-E1-E2-cm)/l2; return v.a; }
  I v=Ip-E1-cm*(I(1)+l2); return v.a;}
// ---- near-equilateral: gradient of alpha_k in (e_i,e_j): need within sqrt3 +- 0.2 for |e|<=0.05
static double grad(I x,I y,int sg){ // cos A=((1+x)^2+(1+y)^2-(1-x-y)^2)/(2(1+x)(1+y)); e_k=-x-y
  if(x.a>0&&y.a>0&&(x+y).a>0.05) return INFINITY; if((x+y).b<-0.05) return INFINITY; if((x+y).a>0.05) return INFINITY;
  I p=I(1)+x,q=I(1)+y,r=I(1)-x-y; I c=(sqr(p)+sqr(q)-sqr(r))/(I(2)*p*q); I s=isqrt(I(1)-sqr(c));
  // dc/dx = (2p+2r)/(2pq) - c/p ; dA/dx=-dc/dx / s ; want -sqrt3 +- .2
  I dx=-((p+r)/(p*q)-c/p)/s; I z=dx+SQ3; return sg>0?(I(0.2)-z).a:(z+I(0.2)).a;}
// ---- r>=0.38: shapes; half-angle tangents t1 (x), t2 (y)
static double KK;
static double farA(I t1,I t2){ if(t2.b<t1.a) return INFINITY; if((I(t2.a)*(I(t2.a)+I(2)*I(t1.a))).a>1) return INFINITY; if((t1*t2).b<0.154) return INFINITY;
  I t3(((I(1)-I(t1.b)*I(t2.b))/(I(t1.b)+I(t2.b))).a,((I(1)-I(t1.a)*I(t2.a))/(I(t1.a)+I(t2.a))).b); if(!(t3.a>0))return -1;
  I lam[3]={(I(1)-t2*t3)/I(2),(I(1)-t1*t3)/I(2),(I(1)-t1*t2)/I(2)}; I t[3]={t1,t2,t3},al[3],e[3],u[3],ao[3]; I k(KK); double E=0,Elo=0;
  for(int i=0;i<3;i++){al[i]=I(2)*iatan(t[i]);e[i]=I(3)*lam[i]-I(1);u[i]=k*(I(1)+e[i]);ao[i]=I(2)*iatan(u[i]);E=std::max(E,std::max(fabs(e[i].a),fabs(e[i].b)));}
  if(E<=0.05) return INFINITY;
  I S=(sqr(lam[0])+sqr(lam[1])+sqr(lam[2]))/I(2)+SQ3*t1*t2*t3/I(2); I sg=isqrt(S)*I(3), sO=(lam[0]+lam[1])*I(3); // Fermat length in units of mean side
  if(al[2].b<2.0943951){} else if(al[2].a>2.0943952)sg=sO; else sg=I(std::min(sg.a,sO.a),std::max(sg.b,sO.b));
  I q=sqr(e[0])+sqr(e[1])+sqr(e[2]), m=e[0]*e[1]*e[2]; I v=I(2)*SQ3*(I(1)-sg/SQ3)-I(4)*sqr(k)*(q+m);
  static const int II[3]={1,0,0},JJ[3]={2,2,1};
  for(int h=0;h<3;h++){int i=II[h],j=JJ[h]; I ka=pos((ao[i]+ao[j]-al[h])/I(2)); if(ka.b>0){ if((ao[i]-ka).a<0||(ao[j]-ka).a<0) return -1; I Z(0); for(int z:{i,j}){I L=I(1)+e[z],qq=I(1)+sqr(u[z]); Z=Z+pos(I(1.45)*I(1.45)*qq/L-L/qq);} v=v-I(2)*ff(ka)/k-(I(1)-icos(ka))*Z; }}
  return v.a;}
int main(int ac,char**av){ bool ok=true; if(ac>3){TH=atof(av[1]);GA=atof(av[2]);ETA=atof(av[3]);}
  ok&=run("case 1, omega<=0.16, 0<=t1<=omega",[](I w,I t){return t.a>w.b?INFINITY:case1(w,t);},0,0.16,0,0.16);
  ok&=run("case 1, 0.16<=omega<=0.54, t1<=0.04",case1,0.16,0.54,0,0.04);
  ok&=run("case 2 (derivative), t2<=0.05",[](I w,I t){return case2(w,t,true);},0,0.54,0,0.05);
  ok&=run("case 2 (value), omega<=0.16, 0.05<=t2<=omega/0.86",[](I w,I t){return case2(w,t,false);},0,0.16,0.05,0.2);
  ok&=run("case 2 (value), omega>=0.16, 0.05<=t2<=omega/0.86",[](I w,I t){return case2(w,t,false);},0.16,0.54,0.05,0.63);
  for(int p=0;p<3;p++){char s[60];sprintf(s,"near-isosceles condition %d",p);ok&=run(s,[p](I b,I e){return niso(b,e,p);},0.75,1,0,ETA);}
  ok&=run("near-equilateral gradient +",[](I x,I y){return grad(x,y,1);},-0.05,0.05,-0.05,0.05);
  ok&=run("near-equilateral gradient -",[](I x,I y){return grad(x,y,-1);},-0.05,0.05,-0.05,0.05);
  { // k at r=0.38
    I a=iacos(I(dn(0.38),up(0.38))+I(1)/SQ3); I k=isin(a/I(2))/icos(a/I(2)); KK=k.b; printf("k(0.38) <= %.10f\n",KK);
    ok&=run("r>=0.38, all shapes with x3>=0.154, |e|>=0.05",farA,0.15,0.578,0.15,1.0); }
  // Kubota comparison for r in [0.27,sqrt3/6], t1<=0.04
  { bool g=true; int n=400; double R1=0.28867513459482; for(int i=0;i<n;i++){double r0=0.27+(R1-0.27)*i/n,r1=0.27+(R1-0.27)*(i+1)/n; I a=iacos(I(2)*I(r1)/I(dn(0.96))); double up_=(PI_-I(2)*ff(a)).b; double lo=0,hi=1;for(int q=0;q<50;q++){double m=(lo+hi)/2;if(m/2*sqrt((2-m)/(2+m))<r0)lo=m;else hi=m;} double b=lo-1e-12; if(!((I(b)/I(2)*isqrt((I(2)-I(b))/(I(2)+I(b)))).b<=r0&&up_<2+b-1e-15)){g=false;printf("Kubota comparison fails at %.5f: %.6f vs %.6f\n",r0,up_,2+b);break;}} printf("Kubota comparison r>=0.27, t1<=0.04: %s\n",g?"VERIFIED":"NOT VERIFIED"); ok&=g;}
  // one-variable comparison Kub(2r/(1-x))<C(r)
  { auto cmp=[&](double r0,double r1,double om,int n){ bool g=true; double w=1e9; for(int i=0;i<n;i++){double a=r0+(r1-r0)*i/n,b=r0+(r1-r0)*(i+1)/n; I h=I(2)*I(b)/I(om); if(h.b>=1){g=false;break;} double K=(PI_-I(2)*ff(iacos(I(h.b)))).b; I c=I(a)+I(1)/SQ3; double C=c.b>=1?PIlo:(PI_-I(6)*ff(iacos(I(c.a)))).a; w=std::min(w,C-K); if(!(K<C)){g=false;printf("  fails r=%.6f K=%.8f C=%.8f\n",a,K,C);break;}} printf("Kub(2r/%.3f)<C(r) on [%.4f,%.6f]: %s (gap >= %.2g)\n",om,r0,r1,g?"VERIFIED":"NOT VERIFIED",w); return g;};
    ok&=cmp(0.2886751345,0.42264973082,0.95,4000); ok&=cmp(0.38,0.42264973082,0.846,40000);
    I x(0.76); bool h=(ff(x)-I(3)*ff(PI_/I(6))).a>0; printf("f(0.76)>3f(pi/6): %s\n",h?"VERIFIED":"NOT VERIFIED"); ok&=h;
    I th=iacos(I(dn(0.38),up(0.38))+I(1)/SQ3); bool h2=(ff(I(1.45)*I(th.b))-I(3)*ff(I(th.b))).a>0; printf("f(1.45 a)>3 f(a) at a=a*(0.38): %s\n",h2?"VERIFIED":"NOT VERIFIED"); ok&=h2; }
  printf("ALL LEMMA CHECKS: %s\n",ok?"VERIFIED":"NOT VERIFIED"); return !ok;}
