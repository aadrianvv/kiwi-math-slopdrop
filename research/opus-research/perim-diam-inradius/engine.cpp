#include "ia.h"
#include <vector>
#include <cstdlib>
#include <cstring>
using std::min; using std::max;
// regimes: 'B': r in [.2, sqrt3/6], l3>1 ; 'A': r in [sqrt3/6, .4]
static char MODE='B';
static double WMAX=0.06; static bool NOCH=false;
static double ETA0=0.03,B0=0.75,T1MIN=0.13,Q0=0.0;
struct Geo{double al[3],l[3],h[3],s[3],c[3],per,sig;};
static Geo geo(double r,double t1,double t2){Geo g;double t3=(1-t1*t2)/(t1+t2);double t[3]={t1,t2,t3};
  for(int i=0;i<3;i++){g.al[i]=2*atan(t[i]);double q=1+t[i]*t[i];g.s[i]=2*t[i]/q;g.c[i]=(1-t[i]*t[i])/q;}
  g.l[0]=r*(1/t2+1/t3);g.l[1]=r*(1/t1+1/t3);g.l[2]=r*(1/t1+1/t2);g.per=g.l[0]+g.l[1]+g.l[2];
  for(int i=0;i<3;i++)g.h[i]=r*g.per/g.l[i];
  double S=0;for(int i=0;i<3;i++)S+=g.l[i]*g.l[i];
  g.sig=(g.al[2]>=2*M_PI/3)?g.l[0]+g.l[1]:sqrt(S/2+2*sqrt(3.)*g.per*r/2);
  return g;}
// J_k between theta_i and theta_j  (i<j other two)
static const int II[3]={1,0,0},JJ[3]={2,2,1};
struct Cut{double di[3],dj[3];bool ch[3];};
static double lossJ(const Geo&g,const double*a,int k,Cut*cu){ // float loss on J_k by partition
  int i=II[k],j=JJ[k];double L=g.al[k],ai=a[i],aj=a[j];
  auto P=[&](double A,double d){return d-sin(A)+sin(A-d);};
  // no chord: cuts
  double di=min(ai,L),dj=min(aj,L); if(di+dj>L){double c=(ai+aj-L)/2; di=ai-c;dj=aj-c; if(di<0){di=0;dj=min(aj,L);} if(dj<0){dj=0;di=min(ai,L);} }
  double v=P(ai,di)+P(aj,dj); bool ch=false; 
  if(g.l[k]<1.0&&!NOCH){ // chord loss 1-l sin(t+al_j), t from theta_i ; compare with window loss 1-cos(ai-t)
    double beta=g.al[j],l=g.l[k];
    // crossing: l sin(t+beta)=cos(ai-t) near theta_i: bisect on [0,di]; chord better when l sin< cos
    auto cr=[&](double A,double bet,double dmax){ auto F=[&](double t){return cos(A-t)-l*sin(t+bet);}; // >0 chord better
        if(F(0)>=-1e-13) return 0.0; if(F(dmax)<=0) return dmax; double lo=0,hi=dmax; for(int q=0;q<45;q++){double m=(lo+hi)/2; if(F(m)>0)hi=m; else lo=m;} return hi;};
    double ei=cr(ai,beta,min(ai,L)), ej=cr(aj,g.al[i],min(aj,L));
    if(ei+ej<L){ double c=(L-ei-ej)+l*(cos(L-ej+beta)-cos(ei+beta)); double v2=P(ai,ei)+P(aj,ej)+c; if(v2>v){v=v2;di=ei;dj=ej;ch=true;} }
  }
  if(cu){cu->di[k]=di;cu->dj[k]=dj;cu->ch[k]=ch;}
  return v;}
static double Loss(const Geo&g,const double*w,Cut*cu){double a[3];for(int i=0;i<3;i++)a[i]=acos(min(1.0,max(-1.0,w[i])));double v=0;for(int k=0;k<3;k++)v+=lossJ(g,a,k,cu);return v;}
template<class F> static double golden(F f,double lo,double hi,int n){const double R=0.6180339887498949;double x1=hi-R*(hi-lo),x2=lo+R*(hi-lo),f1=f(x1),f2=f(x2);
  for(int i=0;i<n;i++){ if(f1<=f2){hi=x2;x2=x1;f2=f1;x1=hi-R*(hi-lo);f1=f(x1);} else {lo=x1;x1=x2;f1=f2;x2=lo+R*(hi-lo);f2=f(x2);} } return f1<f2?x1:x2;}
struct Dual{double w[3];Cut cu;double mu;int type;double val;};
static Dual center(double r,const Geo&g,int type){Dual D;D.type=type;double A[3],b;double ub[3];for(int i=0;i<3;i++)ub[i]=min(1.0,g.h[i]);double lb=2*r;
  if(type==0){A[0]=g.s[0];A[1]=g.s[1];A[2]=0;b=g.s[0]*g.s[1]*(g.l[2]+1);} else {for(int i=0;i<3;i++)A[i]=g.l[i]/g.per;b=r+g.sig/g.per;}
  double w[3];
  if(type==0){w[2]=ub[2]; auto w2=[&](double x){return max(lb,min(ub[1],(b-A[0]*x)/A[1]));};
     double xm=max(lb,min(ub[0],(b-A[1]*lb)/A[0])); double x=golden([&](double x){double v[3]={x,w2(x),w[2]};return Loss(g,v,0);},lb,xm,40);
     // endpoints
     double be=1e9,bx=x; for(double y:{lb,xm,x}){double v[3]={y,w2(y),w[2]};double q=Loss(g,v,0);if(q<be-1e-15){be=q;bx=y;}} w[0]=bx;w[1]=w2(bx);
  } else { auto w3=[&](double x,double y){return max(lb,min(ub[2],(b-A[0]*x-A[1]*y)/A[2]));};
     double by=0; auto inner=[&](double x){double y=golden([&](double y){double v[3]={x,y,w3(x,y)};return Loss(g,v,0);},lb,ub[1],17);by=y;double v[3]={x,y,w3(x,y)};double q=Loss(g,v,0);double v2[3]={x,ub[1],w3(x,ub[1])};double q2=Loss(g,v2,0);if(q2<=q){by=ub[1];q=q2;}return q;};
     double x=golden(inner,lb,ub[0],17); double q=inner(x); double q2=inner(ub[0]); if(q2<=q)x=ub[0]; inner(x); w[0]=x;w[1]=by;w[2]=w3(x,by);}
  for(int i=0;i<3;i++){if(w[i]>1-1e-9)w[i]=1-1e-9; D.w[i]=w[i];}
  D.val=Loss(g,w,&D.cu);
  double G[3]={0,0,0}; for(int k=0;k<3;k++){int i=II[k],j=JJ[k];double ai=acos(w[i]),aj=acos(w[j]);G[i]+=(cos(ai-D.cu.di[k])-w[i])/sin(ai);G[j]+=(cos(aj-D.cu.dj[k])-w[j])/sin(aj);}
  double act=0;for(int i=0;i<3;i++)act+=A[i]*w[i];
  if(act<b-1e-7){D.mu=0;return D;}
  double m=1e9;for(int i=0;i<3;i++)if(A[i]>0&&w[i]>lb+1e-6)m=min(m,G[i]/A[i]); D.mu=m<1e8?m:0;
  return D;}
static I SQ3(1.7320508075688772,1.7320508075688774);
struct Box{double r0,r1,x0,x1,y0,y1;};
static I ff(I a){ // a - sin a increasing on [0,pi]
  return I((I(a.a)-isin(I(a.a))).a,(I(a.b)-isin(I(a.b))).b);}
static double targetLo(double r){ // rigorous lower bound of U at r (float point)
  I R(r);
  if(MODE=='A'){ I w=R+I(1)/SQ3; I a=iacos(w); if(w.b>=1) return PIlo; return (PI_-I(6)*ff(a)).a; }
  I a=iacos(I(2)*R); double S=(PI_-I(2)*ff(a)).a; 
  double lo=0,hi=1; for(int i=0;i<50;i++){double m=(lo+hi)/2; if(m/2*sqrt((2-m)/(2+m))<r)lo=m;else hi=m;}
  double b=lo-1e-13; I B(b); if(b>0&&(B/I(2)*isqrt((I(2)-B)/(I(2)+B))).b<=r) S=max(S,(I(2)+B).a); return S;}
// returns rigorous upper bound of p on box
static double ubound(const Box&B,const Dual&D){
  I r(B.r0,B.r1),t1(B.x0,B.x1),t2(B.y0,B.y1);
  // t3 decreasing in both
  I t3((I(1)-I(B.x1)*I(B.y1)).a>0?((I(1)-I(B.x1)*I(B.y1))/(I(B.x1)+I(B.y1))).a:0,((I(1)-I(B.x0)*I(B.y0))/(I(B.x0)+I(B.y0))).b);
  I t[3]={t1,t2,t3},al[3],s[3],c[3],l[3],h[3];
  I e1=inv(t1),e2=inv(t2),e3((I(1)/I(t3.b)).a,t3.a>0?(I(1)/I(t3.a)).b:INFINITY);
  for(int i=0;i<3;i++){al[i]=I(2)*iatan(t[i]);s[i]=isin(al[i]);c[i]=icos(al[i]);}
  l[0]=r*(e2+e3);l[1]=r*(e1+e3);l[2]=r*(e1+e2);
  I x3=t1*t2; // h_i=2r/(1-x_i), x3=t1t2; x2=t1 t3, x1=t2 t3 ; 1-x1 = t1(t2+t3) = t1(1+t2^2)/(t1+t2) = (1+t2^2)/(1+t2/t1)
  I om1=(I(1)+sqr(t2))/(I(1)+t2/t1), om2=(I(1)+sqr(t1))/(I(1)+t1/t2), om3=I(1)-x3;
  h[0]=I(2)*r/om1;h[1]=I(2)*r/om2;h[2]=I(2)*r/om3;
  I lam[3]={om1/I(2),om2/I(2),om3/I(2)}; // l_i/per
  I A[3],b;
  if(D.type==0){A[0]=s[0];A[1]=s[1];A[2]=I(0);b=s[0]*s[1]+I(4)*r*(t1+t2)/((I(1)+sqr(t1))*(I(1)+sqr(t2)));}
  else{for(int i=0;i<3;i++)A[i]=lam[i]; b=I(0);
     // sigma/per: sigma^2=(sum l^2)/2+2 sqrt3 |T|, |T|=r per/2 ; r/per = t1t2t3 =: X (per=r/X... area=r^2/X)
     I q=I(0);for(int i=0;i<3;i++)q=q+sqr(lam[i]); I rp=t1*t2*t3; I sF=isqrt(q/I(2)+SQ3*rp/I(2)); I sO=lam[0]+lam[1];
     I sg; if(al[2].b<2.0943951)sg=sF; else if(al[2].a>2.0943952)sg=sO; else sg=I(min(sF.a,sO.a),max(sF.b,sO.b)); b=r+sg;}
  I loss(0); I G[3]={I(0),I(0),I(0)};
  I a0[3];for(int i=0;i<3;i++)a0[i]=iacos(I(D.w[i]));
  for(int k=0;k<3;k++){int i=II[k],j=JJ[k];double di=min(D.cu.di[k],a0[i].a),dj=min(D.cu.dj[k],a0[j].a);
    double ex=dn(di+dj-al[k].a); ex=di+dj-al[k].a; if(ex>-1e-12){ex+=2e-12; di-=ex/2;dj-=ex/2; if(di<0){dj+=di;di=0;} if(dj<0){di+=dj;dj=0;} di=max(0.0,di);dj=max(0.0,dj);}
    if(!((I(di)+I(dj)).b<=al[k].a)){di=0;dj=0;}
    auto side=[&](int m,double d){ if(d<=0)return; I aa=a0[m]; I u=aa-I(d); loss=loss+(I(d)-isin(aa)+isin(u)); G[m]=G[m]+(icos(u)-I(D.w[m]))/isin(aa);};
    side(i,di);side(j,dj);
    if(D.cu.ch[k]){ I lo(di); I len=al[k]-I(di)-I(dj); // cos(al_k-dj+al_j) = -cos(al_i+dj)
       I ch=len-l[k]*(icos(al[i]+I(dj))+icos(al[j]+I(di))); loss=loss+I(ch.a>0||true?ch.a:0,ch.b);}
  }
  double lb=dn(2*B.r0); I res=b; for(int i=0;i<3;i++)res=res-A[i]*I(D.w[i]); I tot=PI_-loss+I(D.mu)*res;
  for(int i=0;i<3;i++){I d=G[i]-I(D.mu)*A[i]; double u=min(1.0,h[i].b); I y=I(min(lb,u),u)-I(D.w[i]); I v=d*y; tot=tot+I(v.b,v.b);}
  return tot.b;}
// ---- centred bound for regime A, triple constraint, no chords (value function linear in r for a fixed dual) ----
struct Side{double c[2];};
static double Gf(const double*c,double w){double a=acos(w),v=0;for(int q=0;q<2;q++)v+=cos(max(0.0,a-c[q]))-w;return v/sin(a);}
static I GI(const double*c,double w){I a=iacos(I(w)),v(0);for(int q=0;q<2;q++)v=v+icos(pos(a-I(c[q])))-I(w);return v/isin(a);}
static I HI(const double*c,double w){I a=iacos(I(w)),v(0);for(int q=0;q<2;q++)v=v+ff(a)-ff(pos(a-I(c[q])));return v;}
static double solveG(const double*c,double m){double lo=1e-6,hi=1-1e-12;for(int q=0;q<60;q++){double x=(lo+hi)/2;if(Gf(c,x)>m)lo=x;else hi=x;}return (lo+hi)/2;}
struct Tq{I lam[3],sg,al[3];};
static Tq shapeI(I t1,I t2,I t3){Tq q;q.lam[2]=(I(1)-t1*t2)/I(2);q.lam[1]=(I(1)-t1*t3)/I(2);q.lam[0]=(I(1)-t2*t3)/I(2);
  I S=(sqr(q.lam[0])+sqr(q.lam[1])+sqr(q.lam[2]))/I(2)+SQ3*t1*t2*t3/I(2);q.sg=isqrt(S);I t[3]={t1,t2,t3};for(int i=0;i<3;i++)q.al[i]=I(2)*iatan(t[i]);return q;}
static bool centred(const Box&B,const Dual&D,double&slack){ // true if verified p<target on the box
  for(int k=0;k<3;k++)if(D.cu.ch[k])return false; if(!(D.mu>0))return false;
  I t1(B.x0,B.x1),t2(B.y0,B.y1); I t3(((I(1)-I(B.x1)*I(B.y1))/(I(B.x1)+I(B.y1))).a,((I(1)-I(B.x0)*I(B.y0))/(I(B.x0)+I(B.y0))).b); if(!(t3.a>0))return false;
  Tq Q=shapeI(t1,t2,t3); if(!(Q.al[2].b<2.0943951))return false;
  double cs[3][2];int cn[3]={0,0,0};
  for(int k=0;k<3;k++){int i=II[k],j=JJ[k];double di=D.cu.di[k],dj=D.cu.dj[k];double ex=di+dj-Q.al[k].a+1e-12; if(ex>0){di=max(0.0,di-ex/2);dj=max(0.0,dj-ex/2);} if(!((I(di)+I(dj)).b<=Q.al[k].a))return false; cs[i][cn[i]++]=di;cs[j][cn[j]++]=dj;}
  double xc=(B.x0+B.x1)/2,yc=(B.y0+B.y1)/2; I X(xc),Y(yc); I Z=(I(1)-X*Y)/(X+Y); Tq C=shapeI(X,Y,Z); I mu(D.mu);
  I P=PI_+mu*C.sg; I w[3];
  for(int i=0;i<3;i++){ // enlarge cut when window ends inside: a cut beyond a_i is harmless since the integrand is the (nonnegative) loss, profile taken 0 there
    I m=mu*C.lam[i]; double x=solveG(cs[i],(m.a+m.b)/2); I g=GI(cs[i],x)-m; P=P-HI(cs[i],x)-m*I(x)+I(0,max(fabs(g.a),fabs(g.b)));
    I M=mu*Q.lam[i]; double wl=solveG(cs[i],M.b)-1e-9, wh=solveG(cs[i],M.a)+1e-9; if(wl<=0||wh>=1)return false; if(!(GI(cs[i],wl).a>=M.b&&GI(cs[i],wh).b<=M.a))return false; w[i]=I(wl,wh);}
  I den=sqr(t1+t2); I t31=-(I(1)+sqr(t2))/den,t32=-(I(1)+sqr(t1))/den; I d[3][2]; 
  d[2][0]=-t2/I(2);d[2][1]=-t1/I(2);d[1][0]=-(t3+t1*t31)/I(2);d[1][1]=-(t1*t32)/I(2);d[0][0]=-(t2*t31)/I(2);d[0][1]=-(t3+t2*t32)/I(2);
  I X1=t2*t3+t1*t2*t31, X2=t1*t3+t1*t2*t32; double wr=D.w[2]; double rad[2]={up((B.x1-B.x0)/2*(1+1e-12)),up((B.y1-B.y0)/2*(1+1e-12))};
  for(int j=0;j<2;j++){I dS=Q.lam[0]*d[0][j]+Q.lam[1]*d[1][j]+Q.lam[2]*d[2][j]+SQ3*(j?X2:X1)/I(2); I g=dS/(I(2)*Q.sg); for(int i=0;i<3;i++)g=g-(w[i]-I(wr))*d[i][j]; g=g*mu; P=P+I(max(fabs(g.a),fabs(g.b)))*I(rad[j]);}
  double s0=targetLo(B.r0)-(P+mu*I(B.r0)).b, s1=targetLo(B.r1)-(P+mu*I(B.r1)).b; slack=min(s0,s1); return slack>0;}
static long cnt=0,fail=0; static double minw=1e-4; static double worst=1e9;
static bool skip(const Box&B){
  if(B.y1<B.x0) return true; if((I(B.y0)*(I(B.y0)+I(2)*I(B.x0))).a>1) return true; // t2>t3
  if(MODE=='B'){ if((I(B.r1)*(inv(I(B.x0))+inv(I(B.y0)))).b<=1) return true;
     // N2 : l2/l3>=1-eta0, l1/l3>=B0 on the whole box.  l_i/l_3 = om_i/om3
     I t1(B.x0,B.x1),t2(B.y0,B.y1); I om1=(I(1)+sqr(t2))/(I(1)+t2/t1), om2=(I(1)+sqr(t1))/(I(1)+t1/t2), om3=I(1)-t1*t2;
     if((om2/om3).a>=1-ETA0&&(om1/om3).a>=B0) return true; }
  else { I t1(B.x0,B.x1),t2(B.y0,B.y1); I om1=(I(1)+sqr(t2))/(I(1)+t2/t1), om2=(I(1)+sqr(t1))/(I(1)+t1/t2), om3=I(1)-t1*t2;
     // near equilateral: e_i=3 om_i/2 -1 ; skip if max|e_i|<=Q0
     I e1=I(1.5)*om1-I(1),e2=I(1.5)*om2-I(1),e3=I(1.5)*om3-I(1); double m=0; for(I e:{e1,e2,e3})m=max(m,max(fabs(e.a),fabs(e.b))); if(m<=Q0) return true;
     // Kubota with w3<=h3
     I h=I(2)*I(B.r1)/om3; if(h.b<1&&(PI_-I(2)*ff(iacos(I(h.b)))).b<targetLo(B.r0)) return true; }
  return false;}
static void rec(const Box&B,int dep){cnt++; if(skip(B))return; double T=targetLo(B.r0);
  double rc=(B.r0+B.r1)/2,xc=(B.x0+B.x1)/2,yc=(B.y0+B.y1)/2; if(yc<xc)yc=xc; double wd=max({(B.r1-B.r0)*2,B.x1-B.x0,B.y1-B.y0});
  Geo g=geo(rc,xc,yc); double best=1e9; 
  if(wd<WMAX){ int first=(MODE=='A')?1:0; Dual D=center(rc,g,first); if(MODE=='A'){double sl; if(centred(B,D,sl)){worst=min(worst,sl);return;} if(D.cu.ch[0]||D.cu.ch[1]||D.cu.ch[2]){NOCH=true;Dual N=center(rc,g,1);NOCH=false; if(centred(B,N,sl)){worst=min(worst,sl);return;}}} best=ubound(B,D); if(!(best<T)&&(M_PI-D.val>T-0.002)&&(MODE=='A'||g.al[2]<2.6)){Dual E=center(rc,g,1-first); best=min(best,ubound(B,E));} if(best<T){worst=min(worst,T-best);return;}
    if(wd<minw){fail++; if(fail<20)printf("FAIL r %.5f t %.5f %.5f bound %.6f target %.6f  center %.6f\n",rc,xc,yc,best,T,M_PI-D.val);return;} }
  Box C=B,E=B; double wr=(B.r1-B.r0)*2,wx=B.x1-B.x0,wy=B.y1-B.y0; if(wr>=wx&&wr>=wy){C.r1=E.r0=rc;} else if(wx>=wy){C.x1=E.x0=(B.x0+B.x1)/2;} else {C.y1=E.y0=(B.y0+B.y1)/2;}
  rec(C,dep+1);rec(E,dep+1);}
int main(int ac,char**av){ MODE=av[1][0]; double r0=atof(av[2]),r1=atof(av[3]); minw=atof(av[4]); if(MODE=='A')Q0=atof(av[5]); 
  if(ac>6)T1MIN=atof(av[6]);
  int n=max(1,(int)ceil((r1-r0)/0.01)); for(int i=0;i<n;i++){Box B{r0+(r1-r0)*i/n,i==n-1?r1:r0+(r1-r0)*(i+1)/n,T1MIN,0.578,T1MIN,1.0}; long c0=cnt; rec(B,0); printf("r [%.4f,%.4f] boxes %ld fails %ld worst %.2e\n",B.r0,B.r1,cnt-c0,fail,worst);fflush(stdout);} 
  printf("%s total boxes %ld fails %ld\n",fail?"NOT VERIFIED":"VERIFIED",cnt,fail); }
