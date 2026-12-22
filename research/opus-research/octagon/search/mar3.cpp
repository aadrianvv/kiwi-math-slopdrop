// symmetric polygon: half has n crossing segments and n connector segments. crossing i on x=X[i]+K[i]*y ; arc i: heights A[i],B[i]>0 (sign alternates)
#include <bits/stdc++.h>
using namespace std; typedef double D; const D S2=sqrt(2.0);
int n; mt19937_64 rng; D U(){return uniform_real_distribution<D>(0,1)(rng);} D N(){return normal_distribution<D>()(rng);}
struct V{D x,y;}; static V v[80]; static int M; // M=4n vertices, seg i = v[i]->v[i+1]; seg 0 = connector? we set v[2i]=T1 of arc i (end of crossing i), v[2i+1]=T2 of arc i (start of crossing i+1)
static inline D cr(V a,V b){return a.x*b.y-a.y*b.x;} static inline V sub(V a,V b){return {a.x-b.x,a.y-b.y};}


struct Node{int pin; D x,y;}; struct P{ vector<Node> q; D phi; }; static int H; static D EPS=0;
bool verts(const P&p){ D X[4]={cos(M_PI/4+p.phi),cos(p.phi),cos(M_PI/4-p.phi),sin(p.phi)}; int k=p.q.size(); if(k>26)return false; for(int i=0;i<k;i++){auto&z=p.q[i]; if(z.pin>=0&&z.pin<4)v[i]={X[z.pin],0}; else if(z.pin<0)v[i]={z.x,z.y};}
 for(int i=0;i<k;i++){auto&z=p.q[i]; if(z.pin==4){ if(z.x<=0)return false; V T=v[i+1]; v[i]={X[1]+z.x*(X[1]-T.x),-z.x*T.y}; } if(z.pin==5){ if(z.x<=0)return false; V T=v[i-1]; v[i]={X[2]+z.x*(X[2]-T.x),-z.x*T.y}; } }
 H=k;M=2*k; for(int i=0;i<k;i++)v[k+i]={-v[i].x,-v[i].y}; return true;}
int simple(){ int c=0; for(int i=0;i<H;i++)for(int j=i+2;j<M;j++){ if((j+1)%M==i)continue; V a=v[i],b=v[(i+1)%M],e=v[j],f=v[(j+1)%M]; D d1=cr(sub(b,a),sub(e,a)),d2=cr(sub(b,a),sub(f,a)),d3=cr(sub(f,e),sub(a,e)),d4=cr(sub(f,e),sub(b,e)); if(d1*d2<=0&&d3*d4<=0)c++; }
 for(int i=0;i<H;i++){V a=v[i],b=v[(i+1)%M]; if(hypot(a.x-b.x,a.y-b.y)<1e-6)c++;} return c;}
long tot=0;
#define SLN(f) (EPS*1.5*(fabs(ND[f][e1])+fabs(ND[f][e0])))
#define SLT(f) (EPS*1.5*(fabs(TD[f][e1])+fabs(TD[f][e0])+L2[f]))

struct Oc{double a,b,c,d,mg;}; static vector<Oc> OL; // p0=(a,b), p1=(c,d)
double pairCost(){ // affine-invariant proximity; L columns v0=p0, v2=S2*p1-p0
 double tot=0; int k=OL.size(); if(k>160)return 1.0*k; vector<array<double,4>> L(k); for(int i=0;i<k;i++){auto&o=OL[i]; L[i]={o.a,S2*o.c-o.a,o.b,S2*o.d-o.b};}
 for(int i=0;i<k;i++){ auto&A=L[i]; double det=A[0]*A[3]-A[1]*A[2]; double best=2; for(int j=0;j<k;j++)for(int sg=1;sg>=-1;sg-=2){ if(i==j&&sg>0)continue; auto&B=L[j]; double m0=sg*(A[3]*B[0]-A[1]*B[2])/det,m1=sg*(A[3]*B[1]-A[1]*B[3])/det,m2=sg*(-A[2]*B[0]+A[0]*B[2])/det,m3=sg*(-A[2]*B[1]+A[0]*B[3])/det;
   if(fabs(m0*m0+m2*m2-1)<1e-6&&fabs(m1*m1+m3*m3-1)<1e-6&&fabs(m0*m1+m2*m3)<1e-6)continue; double d=sqrt((m0-1)*(m0-1)+m1*m1+m2*m2+(m3-1)*(m3-1)); if(d<best)best=d; }
  tot+=0.3+0.35*best+0.3*OL[i].mg; } return tot; }

int count(D&soft,bool print=false){ tot++; const int m=M; static D NP[60][60],ND[60][60],NQ[60][60],TP[60][60],TD[60][60],TQ[60][60]; static D h[60],L2[60],tp[60]; static V Dd[60];
 for(int i=0;i<m;i++)Dd[i]=sub(v[(i+1)%m],v[i]);
 static D sl[60]; for(int f=0;f<m;f++)sl[f]=EPS*4*(1+0*f);
 for(int f=0;f<m;f++){ V d=Dd[f]; L2[f]=d.x*d.x+d.y*d.y; h[f]=cr(d,v[f]); tp[f]=d.x*v[f].x+d.y*v[f].y; for(int e=0;e<m;e++){ NP[f][e]=cr(d,v[e]);ND[f][e]=cr(d,Dd[e]);NQ[f][e]=NP[f][e]+ND[f][e];TP[f][e]=d.x*v[e].x+d.y*v[e].y;TD[f][e]=d.x*Dd[e].x+d.y*Dd[e].y;TQ[f][e]=TP[f][e]+TD[f][e];}}
 int c=0; soft=0; OL.clear();
 for(int e0=0;e0<m/2;e0++)for(int e1=0;e1<m;e1++){ static int l3[60]; int n3=0;
  for(int f=0;f<m;f++){ // p1 - S2 p0 on f possible?
    D a=NP[f][e1],b=NQ[f][e1],q=S2*NP[f][e0],w=S2*NQ[f][e0]; if(max(a,b)-min(q,w)<h[f]-SLN(f)||min(a,b)-max(q,w)>h[f]+SLN(f))continue; a=TP[f][e1],b=TQ[f][e1],q=S2*TP[f][e0],w=S2*TQ[f][e0]; if(max(a,b)-min(q,w)<tp[f]-SLT(f)||min(a,b)-max(q,w)>tp[f]+L2[f]+SLT(f))continue; l3[n3++]=f;}
  if(!n3)continue;
  for(int e2=0;e2<m;e2++){ D a=S2*NP[e2][e1],b=S2*NQ[e2][e1],q=NP[e2][e0],w=NQ[e2][e0]; if(max(a,b)-min(q,w)<h[e2]-SLN(e2)||min(a,b)-max(q,w)>h[e2]+SLN(e2))continue; a=S2*TP[e2][e1],b=S2*TQ[e2][e1],q=TP[e2][e0],w=TQ[e2][e0]; if(max(a,b)-min(q,w)<tp[e2]-SLT(e2)||min(a,b)-max(q,w)>tp[e2]+L2[e2]+SLT(e2))continue;
   D a2=S2*ND[e2][e1],b2=-ND[e2][e0],r2=h[e2]-S2*NP[e2][e1]+NP[e2][e0];
   for(int z=0;z<n3;z++){int e3=l3[z]; D a3=ND[e3][e1],b3=-S2*ND[e3][e0],r3=h[e3]-NP[e3][e1]+S2*NP[e3][e0]; D det=a2*b3-b2*a3; if(fabs(det)<1e-14*(fabs(a2*b3)+1e-30))continue; D t=(r2*b3-b2*r3)/det,s=(a2*r3-r2*a3)/det; if(!(s>=-EPS&&s<=1+EPS&&t>=-EPS&&t<=1+EPS))continue;
    D u2=(S2*(TP[e2][e1]+t*TD[e2][e1])-(TP[e2][e0]+s*TD[e2][e0])-tp[e2])/L2[e2]; if(!(u2>=-EPS&&u2<=1+EPS))continue; D u3=((TP[e3][e1]+t*TD[e3][e1])-S2*(TP[e3][e0]+s*TD[e3][e0])-tp[e3])/L2[e3]; if(!(u3>=-EPS&&u3<=1+EPS))continue;
    V p0={v[e0].x+s*Dd[e0].x,v[e0].y+s*Dd[e0].y},p1={v[e1].x+t*Dd[e1].x,v[e1].y+t*Dd[e1].y}; D ar=cr(p0,p1); if(fabs(ar)<1e-12)continue; c++; auto g=[](D u){return min(u,1-u);}; D mg=min(min(g(s),g(t)),min(g(u2),g(u3))); OL.push_back({p0.x,p0.y,p1.x,p1.y,mg});
    if(print)printf("  oct %d %d %d %d area %.6f marg %.6f\n",e0,e1,e2,e3,ar,mg);
   } } }
 soft=pairCost(); int x=0,y=0; const D mu=S2-1; for(int e=0;e<m/2;e++)for(int f=0;f<m;f++){ if(f%(m/2)==e)continue; D d=mu*ND[f][e]; if(d==0)continue; D s=(h[f]-mu*NP[f][e])/d; if(s<0||s>1)continue; D u=(mu*(TP[f][e]+s*TD[f][e])-tp[f])/L2[f]; if(u<0||u>1)continue; if((f-e+m)%m<m/2)x++;else y++;}
 soft+=5*((x/2)%2+(y/2)%2); if(print)printf("  x %d y %d\n",x,y); return c; }


void dump(const P&p,FILE*f){ fprintf(f,"%.17g %d\n",p.phi,(int)p.q.size()); for(auto&z:p.q)fprintf(f,"%d %.17g %.17g\n",z.pin,z.x,z.y); fflush(f);}
bool load(P&p,const char*fn){ ifstream f(fn); int k; if(!(f>>p.phi>>k))return false; p.q.resize(k); for(auto&z:p.q)f>>z.pin>>z.x>>z.y; return true;}
int main(int argc,char**argv){ // in out seed time sizeWeight   : maximize eps with c_eps=0, reduce H
 P p; if(!load(p,argv[1]))return 1; rng.seed(atoi(argv[3])); D tlim=atof(argv[4]); D eps=0; auto T0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<D>(chrono::steady_clock::now()-T0).count();};
 auto ok=[&](P&q,D e){ if(q.phi<0.02||q.phi>M_PI/8-0.02)return false; if(!verts(q))return false; for(int i=0;i<H;i++)if(fabs(v[i].x)>60||fabs(v[i].y)>60)return false; if(simple())return false; EPS=e; D s; return count(s)==0; };
 D s; verts(p); printf("H %d simple %d ",H,simple()); EPS=0; int c=count(s,true); printf("c %d\n",c); if(c){return 1;}
 D last=0; int stall=0; while(el()<tlim){ P q=p; int k=q.q.size(); D sc=exp(-5*U()); if(rng()%4000==0)eps*=0.2; int r=rng()%3000; if(r)r=1+rng()%29;
  if(r==0){ int i=rng()%k; if(q.q[i].pin>=0||(i>0&&q.q[i-1].pin==4))continue; q.q.erase(q.q.begin()+i); if(ok(q,0)){p=q; eps=0; printf("deleted %d -> H %d\n",i,H);} continue; }
  if(r<8){ verts(q); int w=rng()%M; D f=U(); V c={v[w].x+f*(v[(w+1)%M].x-v[w].x),v[w].y+f*(v[(w+1)%M].y-v[w].y)}; D R=exp(-3.5*U()); D dx=N()*sc*R,dy=N()*sc*R; int e=0; for(auto&z:q.q){V a=v[e++]; if(z.pin>=0)continue; D r1=hypot(a.x-c.x,a.y-c.y)/R,r2=hypot(a.x+c.x,a.y+c.y)/R; D w1=r1<1?(1-r1*r1):0,w2=r2<1?(1-r2*r2):0; z.x+=dx*(w1-w2);z.y+=dy*(w1-w2);} }
  else { int reps=1+rng()%2; while(reps--){ auto&z=q.q[rng()%k]; if(z.pin>=0&&z.pin<4)q.phi+=N()*sc*0.2; else {z.x+=N()*sc*0.5*(0.02+fabs(z.x));z.y+=N()*sc*0.5*(0.02+fabs(z.y));} } }
  D e2=eps*(1+0.05*U())+1e-7; if(ok(q,e2)){ while(ok(q,e2*1.3))e2*=1.3; p=q;eps=e2; }
  if(el()-last>10){last=el(); printf("t=%.0f eps %.6g H %d\n",el(),eps,(int)p.q.size()); FILE*f=fopen(argv[2],"w"); dump(p,f); fclose(f); fflush(stdout);} }
 FILE*f=fopen(argv[2],"w"); dump(p,f); fclose(f); dump(p,stdout);
}
