// symmetric 2n-gon, edge i: x = X[i]+K[i]*y, i<n ; edge n+i: x=-X[i]+K[i]*y
#include <bits/stdc++.h>
using namespace std; typedef double D; const D S2=sqrt(2.0);
int n; mt19937_64 rng; D U(){return uniform_real_distribution<D>(0,1)(rng);} D N(){return normal_distribution<D>()(rng);}

struct Oc{double a,b,c,d,mg;}; static vector<Oc> OL; // p0=(a,b), p1=(c,d)
double pairCost(){ // affine-invariant proximity; L columns v0=p0, v2=S2*p1-p0
 double tt=0; int k=OL.size(); if(k>160)return 1.0*k; vector<array<double,4>> L(k); for(int i=0;i<k;i++){auto&o=OL[i]; L[i]={o.a,S2*o.c-o.a,o.b,S2*o.d-o.b};}
 for(int i=0;i<k;i++){ auto&A=L[i]; double det=A[0]*A[3]-A[1]*A[2]; double best=2; for(int j=0;j<k;j++)for(int sg=1;sg>=-1;sg-=2){ if(i==j&&sg>0)continue; auto&B=L[j]; double m0=sg*(A[3]*B[0]-A[1]*B[2])/det,m1=sg*(A[3]*B[1]-A[1]*B[3])/det,m2=sg*(-A[2]*B[0]+A[0]*B[2])/det,m3=sg*(-A[2]*B[1]+A[0]*B[3])/det;
   if(fabs(m0*m0+m2*m2-1)<1e-6&&fabs(m1*m1+m3*m3-1)<1e-6&&fabs(m0*m1+m2*m3)<1e-6)continue; double d=sqrt((m0-1)*(m0-1)+m1*m1+m2*m2+(m3-1)*(m3-1)); if(d<best)best=d; }
  tt+=0.3+0.35*best+0.3*OL[i].mg; } return tt; }
struct P{ vector<D> X,K; vector<D> vx,vy; };
int build(P&p){ int viol=0; int m=2*n; p.vx.assign(m,0);p.vy.assign(m,0); auto X=[&](int i){return i<n?p.X[i]:-p.X[i-n];}; auto K=[&](int i){return p.K[i%n];};
 for(int i=0;i<m;i++){int j=(i+1)%m; D dk=K(i)-K(j); if(fabs(dk)<1e-9)return 999; D y=(X(j)-X(i))/dk; if((i%2==0)?(y<=0):(y>=0))viol+=5; p.vy[i]=y;p.vx[i]=X(i)+K(i)*y; if(fabs(y)>1e4||fabs(y)<1e-3)viol+=1;}
 // edge i from v[i-1] to v[i]; nonadjacent must not meet
 for(int i=0;i<n;i++)for(int j=i+2;j<m;j++){ if((j+1)%m==i)continue; D dk=K(i)-K(j); D y; if(fabs(dk)<1e-12)continue; y=(X(j)-X(i))/dk; auto in=[&](int e){D a=p.vy[(e+m-1)%m],b=p.vy[e]; if(a>b)swap(a,b); return y>=a-1e-7&&y<=b+1e-7;}; if(in(i)&&in(j))viol++;}
 return viol;}
void colla(const P&p,int&x,int&y){ int m=2*n; x=y=0; const D mu=S2-1; for(int e=0;e<n;e++)for(int f=0;f<m;f++){ if(f%n==e)continue; D Xe=p.X[e],Xf=f<n?p.X[f]:-p.X[f-n],Ke=p.K[e],Kf=p.K[f%n]; // mu*(Xe+Ke s)=Xf+Kf mu s
 D dk=mu*(Ke-Kf); D s=(Xf-mu*Xe)/dk; D t=mu*s; auto in=[&](int e,D y){D a=p.vy[(e+m-1)%m],b=p.vy[e]; if(a>b)swap(a,b); return y>=a&&y<=b;}; if(in(e,s)&&in(f,t)){ int d=(f-e+m)%m; if(d<n)x++; else y++; } } }
// count genuine octagon labelings; weight penalty
int count(const P&p, D&soft, int cap, bool print=false){ int m=2*n; int c=0; soft=0; OL.clear(); static D X[40],K[40],lo[40],hi[40];
 for(int i=0;i<m;i++){X[i]=i<n?p.X[i]:-p.X[i-n];K[i]=p.K[i%n];lo[i]=min(p.vy[i],p.vy[(i+m-1)%m]);hi[i]=max(p.vy[i],p.vy[(i+m-1)%m]);}
 // p0=(X0+K0 s,s), p1=(X1+K1 t,t); p2: y=r2 t - s, x: S2(X1+K1 t)-(X0+K0 s)=X2+K2(S2 t - s)
 // p3: y=t-S2 s ; X1+K1 t - S2(X0+K0 s)=X3+K3(t-S2 s)
 for(int e0=0;e0<n;e0++)for(int e1=0;e1<m;e1++)for(int e2=0;e2<m;e2++){ D a=S2*(K[e1]-K[e2]), b=-(K[e0]-K[e2]), r=X[e2]-S2*X[e1]+X[e0]; {D a1=a*lo[e1],a2=a*hi[e1],b1=b*lo[e0],b2=b*hi[e0]; if(r>max(a1,a2)+max(b1,b2)||r<min(a1,a2)+min(b1,b2))continue; D y1=S2*hi[e1]-lo[e0],y0=S2*lo[e1]-hi[e0]; if(y1<lo[e2]||y0>hi[e2])continue;}
  for(int e3=0;e3<m;e3++){ D c1=K[e1]-K[e3], d=-S2*(K[e0]-K[e3]), q=X[e3]-X[e1]+S2*X[e0]; D det=a*d-b*c1; if(fabs(det)<1e-12)continue; D t=(r*d-b*q)/det, s=(a*q-r*c1)/det;
   if(s<lo[e0]||s>hi[e0]||t<lo[e1]||t>hi[e1])continue; D y2=S2*t-s,y3=t-S2*s; if(y2<lo[e2]||y2>hi[e2]||y3<lo[e3]||y3>hi[e3])continue;
   D area=(X[e0]+K[e0]*s)*t-(X[e1]+K[e1]*t)*s; if(fabs(area)<1e-10)continue; 
   c++; D marg=1e9; auto f=[&](D y,int e){D L=hi[e]-lo[e]; marg=min(marg,min(y-lo[e],hi[e]-y)/L);}; f(s,e0);f(t,e1);f(y2,e2);f(y3,e3); OL.push_back({X[e0]+K[e0]*s,s,X[e1]+K[e1]*t,t,min(marg,0.5)});
   if(print)printf("  oct %d %d %d %d area %.6f marg %.6f y %.4f %.4f\n",e0,e1,e2,e3,area,marg,s,t);
   if(c>=cap)return c; } }
 soft=pairCost();{int x,y;colla(p,x,y);soft+=5*((x/2)%2+(y/2)%2);}
 return c; }

int main(int argc,char**argv){ n=atoi(argv[1]); rng.seed(atoi(argv[2])); D tlim=atof(argv[3]); int ITS=argc>5?atoi(argv[5]):4000; D DEC=exp(-5.5/ITS); D TH=argc>6?atof(argv[6]):1.5; int only=argc>4?atoi(argv[4]):-1; vector<vector<int>> pats; {ifstream f("pat"+to_string(n)+".txt"); string l; while(getline(f,l)){istringstream is(l); vector<int> v; int z; while(is>>z)v.push_back(z); if((int)v.size()==n+4)pats.push_back(v);}} auto T0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<D>(chrono::steady_clock::now()-T0).count();};
 int globalbest=1e9; long tot=0; P bp; map<string,int> pat; long tries=0;
 while(el()<tlim){ // random pattern: sequence c,a,b,d with n-4 extras inserted
  D phi=U()*M_PI/8; D a=cos(phi),b=cos(M_PI/4-phi),c=cos(M_PI/4+phi),d=sin(phi);
  auto mk=[&](vector<int>&pos,vector<D>&ex,D phi){ D q[4]={cos(M_PI/4+phi),cos(phi),cos(M_PI/4-phi),sin(phi)}; vector<D> X(n,1e9); for(int i=0;i<4;i++)X[pos[i]]=q[i]; int k=0; for(auto&x:X)if(x>1e8)x=ex[k++]; return X;};
  auto&pt=pats[only>=0?only:rng()%pats.size()]; vector<int> pos(pt.begin()+n,pt.end()); vector<D> ex;
  { vector<D> val(n+2,0); D q[4]={cos(M_PI/4+phi),cos(phi),cos(M_PI/4-phi),sin(phi)}; vector<bool> fx(n+2,false); for(int i=0;i<4;i++){val[pt[pos[i]]]=q[i];fx[pt[pos[i]]]=true;} fx[0]=true;
    for(int i=1;i<=n;i++)if(!fx[i]){ int j=i; while(j<=n&&!fx[j])j++; D hi2=j<=n?val[j]:val[i-1]*1.0+1.0; val[i]=val[i-1]+(hi2-val[i-1])*(0.1+0.8*U()); fx[i]=true; }
    for(int i=0;i<n;i++){bool sel=false; for(int z:pos)sel|=z==i; if(!sel)ex.push_back(pt[i]>0?val[pt[i]]:-val[-pt[i]]);} }
  P p; bool ok=false; p.X=mk(pos,ex,phi); p.K.assign(n,0); for(auto&z:p.K)z=N()*2; int v=build(p); for(int it=0;it<20000&&v;it++){P q=p; q.K[rng()%n]+=N()*exp(N()*1.5)*0.5; if(rng()%8==0)q.K[rng()%n]=N()*2; int v2=build(q); if(v2<=v||U()<0.002){p=q;v=v2;}} ok=v==0; tries++;
  if(!ok)continue; if(getenv("STAT")){int x,y;colla(p,x,y); D so; int c=count(p,so,1000000)/8; string k; for(int z:pt)k+=to_string(z)+","; static map<string,map<string,int>> M; M[k][to_string(x)+"/"+to_string(y)+"/"+to_string(c%2)]++; if(el()>tlim*0.98){for(auto&a:M){printf("%s ",a.first.c_str()); map<string,int> par; for(auto&b:a.second){int x,y,c; sscanf(b.first.c_str(),"%d/%d/%d",&x,&y,&c); par[to_string(x/2%2)+to_string(y/2%2)+":"+to_string(c)]+=b.second;} for(auto&b:par)printf(" %s=%d",b.first.c_str(),b.second); puts("");} return 0;} continue;} D soft; int cc=count(p,soft,100000); D cur=soft; int best=cc; D temp=1.0; int stall=0;
  auto kk=p.K; 
  for(int it=0;it<ITS&&el()<tlim;it++){ temp=TH*pow(DEC,it); P q=p; D ph2=phi; auto ex2=ex; D sc=exp(-3*U()*1.5); 
   int w=rng()%(n+ (n>4?2:1)); if(w<n){ q.K[w]+= N()*sc*(0.1+fabs(q.K[w])); } else if(w==n){ph2=phi+N()*sc*0.2; if(ph2<=0.005||ph2>=M_PI/8-0.005)continue;} else {int z=rng()%ex.size(); ex2[z]+=N()*sc*0.5;}
   q.X=mk(pos,ex2,ph2); if(build(q))continue; D s2; int cap=1000000; int c2=count(q,s2,cap); if(s2<=cur||U()<exp((cur-s2)/temp)){p=q;cur=s2;cc=c2;phi=ph2;ex=ex2;} 
   tot++; if(c2<best){best=c2;bp=q;}
   if(c2==0){ printf("FOUND n=%d phi=%.6f pos",n,ph2); for(int z:pos)printf(" %d",z); printf("\nX"); for(D z:q.X)printf(" %.12f",z); printf("\nK"); for(D z:q.K)printf(" %.12f",z); puts(""); fflush(stdout); return 0;}
  }
  string key; for(int z:pt)key+=to_string(z)+","; if(!pat.count(key)||pat[key]>best){pat[key]=best;} if(best<globalbest){globalbest=best;printf("t=%.0f best %d (labelings; /8 per octagon) key %s end %d\n",el(),best,key.c_str(),cc); D s; {int x,y;colla(bp,x,y);printf("its %ld x %d y %d phi",tot,x,y);} if(best<=16)count(bp,s,1000,true); puts("X");for(D z:bp.X)printf(" %.9f",z);puts("\nK");for(D z:bp.K)printf(" %.9f",z);puts(""); fflush(stdout);} }
 for(auto&k:pat)printf("%s : %d\n",k.first.c_str(),k.second);
}
