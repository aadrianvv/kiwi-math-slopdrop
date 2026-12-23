// sets of dim 0/1 in R^d; f_ij = w_ij projected off v_i,v_j. grow search maximizing 2a+b
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V; int d,m; double dl; vector<int>K; // K[i] in {0,1}
// layout: per set: v(d), x(d); then pairs (i<j by j): w (d) at off(i,j)
int off(int i,int j){return m*2*d+(j*(j-1)/2+i)*d;}
double fg(const V&z,V&g){fill(g.begin(),g.end(),0);double L=0;static V G,dG;G.resize(m);dG.resize(m);
 for(int j=1;j<m;j++)for(int i=0;i<j;i++){const double*w=&z[off(i,j)];double*gw=&g[off(i,j)];const double*r[2];double*gr[2];int n=0;if(K[i]){r[n]=&z[i*2*d];gr[n++]=&g[i*2*d];}if(K[j]){r[n]=&z[j*2*d];gr[n++]=&g[j*2*d];}
  double a=0,b=0,c=0,p=0,q=0;if(n>0)for(int e=0;e<d;e++){a+=r[0][e]*r[0][e];p+=r[0][e]*w[e];}if(n>1)for(int e=0;e<d;e++){b+=r[0][e]*r[1][e];c+=r[1][e]*r[1][e];q+=r[1][e]*w[e];}
  double y0=0,y1=0,D=a*c-b*b;auto sol=[&](double p,double q,double&s,double&t){s=t=0;if(n==1)s=p/a;else if(n==2){s=(c*p-b*q)/D;t=(a*q-b*p)/D;}};sol(p,q,y0,y1);
  double f[16],gf[16];for(int e=0;e<d;e++){f[e]=w[e]-(n>0?y0*r[0][e]:0)-(n>1?y1*r[1][e]:0);gf[e]=0;}
  for(int l=0;l<m;l++){double s=0;const double*x=&z[l*2*d+d];for(int e=0;e<d;e++)s+=x[e]*f[e];G[l]=s;}
  double lo=G[i],s=G[j]-lo,sD=0,sR=0;bool any=false;
  for(int l=0;l<m;l++){dG[l]=0;if(l!=i&&l!=j){double R=(G[l]-lo)/s,A1=max(dl-R,0.),A2=max(R-1+dl,0.);if(A1>0||A2>0){any=true;L+=A1*A1+A2*A2;double dR=2*(A2-A1);dG[l]=dR/s;sD+=dR/s;sR+=dR*R/s;}}}
  if(!any)continue;dG[i]+=sR-sD;dG[j]-=sR;
  for(int l=0;l<m;l++)if(dG[l]!=0){const double*x=&z[l*2*d+d];double*gx=&g[l*2*d+d];for(int e=0;e<d;e++){gx[e]+=dG[l]*f[e];gf[e]+=dG[l]*x[e];}}
  double P=0,Q=0,u,t;if(n>0)for(int e=0;e<d;e++)P+=r[0][e]*gf[e];if(n>1)for(int e=0;e<d;e++)Q+=r[1][e]*gf[e];sol(P,Q,u,t);
  // f = w - M^T y ; y=(MM^T)^-1 M w ; dL = Pgf.dw - y^T dM (Pgf) - (u,t)^T dM f
  double pg[16];for(int e=0;e<d;e++){pg[e]=gf[e]-(n>0?u*r[0][e]:0)-(n>1?t*r[1][e]:0);gw[e]+=pg[e];}
  if(n>0)for(int e=0;e<d;e++)gr[0][e]-=y0*pg[e]+u*f[e];if(n>1)for(int e=0;e<d;e++)gr[1][e]-=y1*pg[e]+t*f[e];}
 return L;}
double dot(const V&a,const V&b){double s=0;for(size_t i=0;i<a.size();i++)s+=a[i]*b[i];return s;}
double lbfgs(V&z,int maxit,double tol){ int N=z.size(),M=40; V g(N),zn(N),gn(N),p(N); double f=fg(z,g); deque<V>S,Y;deque<double>rh; double f0=f;
 for(int it=0;it<maxit;it++){ if(f<tol)break; p=g; vector<double>al(S.size()); for(int k=S.size()-1;k>=0;k--){al[k]=rh[k]*dot(S[k],p);for(int i=0;i<N;i++)p[i]-=al[k]*Y[k][i];}
  double ga=S.empty()?min(1.,1/sqrt(dot(g,g)+1e-300)):1/(rh.back()*dot(Y.back(),Y.back())); for(auto&v:p)v*=ga; for(size_t k=0;k<S.size();k++){double b=rh[k]*dot(Y[k],p);for(int i=0;i<N;i++)p[i]+=S[k][i]*(al[k]-b);}
  double gp=dot(g,p); if(gp<=0){S.clear();Y.clear();rh.clear();p=g;gp=dot(g,g);if(gp<1e-30)break;}
  // weak Wolfe bisection
  double st=1,lo=0,hi=1e300,fn=0;bool ok=false; for(int k=0;k<40;k++){for(int i=0;i<N;i++)zn[i]=z[i]-st*p[i];fn=fg(zn,gn); if(!(fn<=f-1e-4*st*gp)){hi=st;st=.5*(lo+hi);} else if(-dot(gn,p)<-.9*gp){lo=st;st=hi>1e299?2*st:.5*(lo+hi);} else{ok=true;break;}}
  if(!(fn<f)){ if(S.empty())break; S.clear();Y.clear();rh.clear();continue;}
  V s(N),y(N);for(int i=0;i<N;i++){s[i]=zn[i]-z[i];y[i]=gn[i]-g[i];} double sy=dot(s,y); z=zn;g=gn;f=fn; if(sy>1e-300){S.push_back(s);Y.push_back(y);rh.push_back(1/sy);if((int)S.size()>M){S.pop_front();Y.pop_front();rh.pop_front();}}
  if(it%200==199){if(f>f0*0.995)break;f0=f;}
 } return f;}
bool okk(const V&z){ // independent check with conditioning guard
 for(int j=1;j<m;j++)for(int i=0;i<j;i++){vector<V>B;for(int q:{i,j})if(K[q]){V r(z.begin()+q*2*d,z.begin()+q*2*d+d);double n0=sqrt(dot(r,r));for(int rep=0;rep<2;rep++)for(auto&b:B){double t=dot(b,r);for(int e=0;e<d;e++)r[e]-=t*b[e];}double n1=sqrt(dot(r,r));if(n1<1e-5*n0)return false;for(auto&a:r)a/=n1;B.push_back(r);}
  V f(z.begin()+off(i,j),z.begin()+off(i,j)+d);double n0=sqrt(dot(f,f));for(int rep=0;rep<2;rep++)for(auto&b:B){double t=dot(b,f);for(int e=0;e<d;e++)f[e]-=t*b[e];}double n1=sqrt(dot(f,f));if(!(n1>1e-5*n0))return false;for(auto&a:f)a/=n1;
  auto X=[&](int l){double s=0;for(int e=0;e<d;e++)s+=z[l*2*d+d+e]*f[e];return s;};double lo=X(i),s=X(j)-lo;double sz=0;for(int l=0;l<m;l++)for(int e=0;e<d;e++)sz=max(sz,fabs(z[l*2*d+d+e]));if(!(fabs(s)>1e-6*sz))return false;for(int l=0;l<m;l++)if(l!=i&&l!=j){double r=(X(l)-lo)/s;if(!(r>.2*dl&&r<1-.2*dl))return false;}}
 return true;}
struct S{V z;vector<int>K;};
int main(int c,char**v){d=atoi(v[1]);dl=atof(v[2]);double sec=atof(v[3]);int seed=atoi(v[4]);const char*out=v[5];double pseg=atof(v[6]);
 mt19937_64 R(seed);normal_distribution<double>nd;uniform_real_distribution<>U(0,1);auto T=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-T).count();};
 double tol=.25*dl*dl;map<int,vector<S>>pool;int best=0;map<int,long>tr;
 auto score=[](const vector<int>&K){int s=0;for(int k:K)s+=1+k;return s;};
 while(el()<sec){S o;if(best){int lev=best;while(lev>3&&(pool[lev].empty()||U(R)<.35))lev--;if(!pool[lev].empty())o=pool[lev][R()%pool[lev].size()];}
  int M=o.K.size();S n;n.K=o.K;bool up=false;
  if(M>3&&U(R)<.3){vector<int>pts;for(int i=0;i<M;i++)if(!n.K[i])pts.push_back(i);if(pts.size()){up=true;n.K[pts[R()%pts.size()]]=1;}}
  if(M>4&&U(R)<.15){/*drop one*/int q=R()%M;S p;p.K=n.K;p.K.erase(p.K.begin()+q);int m0=M;m=M;auto O=[&](int M,int i,int j){return M*2*d+(j*(j-1)/2+i)*d;};int M1=M-1;p.z.resize(M1*2*d+M1*(M1-1)/2*d);auto id=[&](int a){return a<q?a:a+1;};for(int a=0;a<M1;a++)for(int e=0;e<2*d;e++)p.z[a*2*d+e]=o.z[id(a)*2*d+e];for(int b=1;b<M1;b++)for(int a=0;a<b;a++)for(int e=0;e<d;e++)p.z[O(M1,a,b)+e]=o.z[O(m0,id(a),id(b))+e];o=p;n.K=p.K;M=M1;up=false;}
  if(!up)n.K.push_back(U(R)<pseg);m=n.K.size();K=n.K;n.z.resize(m*2*d+m*(m-1)/2*d);for(auto&q:n.z)q=nd(R);
  double ns=U(R)<.5?0:pow(10.,-1-2*U(R));
  for(int i=0;i<M;i++)for(int e=0;e<2*d;e++)if(e>=d||o.K[i])n.z[i*2*d+e]=o.z[i*2*d+e]+ns*nd(R);
  for(int j=1;j<M;j++)for(int i=0;i<j;i++)for(int e=0;e<d;e++)n.z[off(i,j)+e]=o.z[M*2*d+(j*(j-1)/2+i)*d+e];
  if(!up&&M){V w(M);double sw=0;for(auto&q:w){q=pow(U(R),1+6*U(R));sw+=q;}for(int e=0;e<d;e++){double s=0;for(int l=0;l<M;l++)s+=w[l]/sw*o.z[l*2*d+d+e];n.z[M*2*d+d+e]=s;}
   for(int i=0;i<M;i++)for(int e=0;e<d;e++)n.z[off(i,M)+e]=n.z[M*2*d+d+e]-n.z[i*2*d+d+e]+.3*nd(R);}
  int sc=score(K);tr[sc]++;double f=lbfgs(n.z,2500,tol);
  if(f<tol&&okk(n.z)){auto&pl=pool[sc];for(int i=0;i<m;i++){double s=0;for(int e=0;e<d;e++)s+=n.z[i*2*d+e]*n.z[i*2*d+e];s=1/sqrt(s);for(int e=0;e<d;e++)n.z[i*2*d+e]*=s;}
   for(int j=1;j<m;j++)for(int i=0;i<j;i++){double s=0;for(int e=0;e<d;e++)s+=n.z[off(i,j)+e]*n.z[off(i,j)+e];s=1/sqrt(s);for(int e=0;e<d;e++)n.z[off(i,j)+e]*=s;}
   if(pl.size()<60)pl.push_back(n);else pl[R()%60]=n;if(sc>best){best=sc;int a=0;for(int k:K)a+=k;printf("%.0fs d=%d score %d/%d (segs %d pts %d)\n",el(),d,sc,1<<d,a,m-a);fflush(stdout);ofstream of(out);of.precision(17);of<<m<<" "<<d;for(int k:K)of<<" "<<k;of<<"\n";for(double q:n.z)of<<q<<" ";}}}
 for(auto&p:tr)printf("[%d: %ld/%zu]",p.first,p.second,pool[p.first].size());puts("");}
