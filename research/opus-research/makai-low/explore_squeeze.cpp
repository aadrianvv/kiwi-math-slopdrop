// universal search: slices V_i[j,l]=alpha_ij . X_i[l], rank t_i, V_i[j]+V_j[i]=1, entries in [dl,1-dl] off the ends
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V; int m; vector<int>T,oa,ox; int N; double dl=0; int kq=-1; double lam=0;
double fg(const V&z,V&g){fill(g.begin(),g.end(),0);double L=0;
 for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){const double*a=&z[oa[i]+j*T[i]],*b=&z[oa[j]+i*T[j]];double*ga=&g[oa[i]+j*T[i]],*gb=&g[oa[j]+i*T[j]];
  for(int l=0;l<m;l++){const double*x=&z[ox[i]+l*T[i]],*y=&z[ox[j]+l*T[j]];double p=0,q=0;if(l!=i)for(int e=0;e<T[i];e++)p+=a[e]*x[e];if(l!=j)for(int e=0;e<T[j];e++)q+=b[e]*y[e];
   double r=p+q-1,dp=2*r,dq=2*r;L+=r*r; if(l!=i&&l!=j){double u=max(dl-p,0.),w=max(p-1+dl,0.);L+=u*u+w*w;dp+=2*(w-u);u=max(dl-q,0.),w=max(q-1+dl,0.);L+=u*u+w*w;dq+=2*(w-u);}
   if(l!=i){double*gx=&g[ox[i]+l*T[i]];for(int e=0;e<T[i];e++){ga[e]+=dp*x[e];gx[e]+=dp*a[e];}}
   if(l!=j){double*gy=&g[ox[j]+l*T[j]];for(int e=0;e<T[j];e++){gb[e]+=dq*y[e];gy[e]+=dq*b[e];}}}}
 if(kq>=0){for(int j=0;j<m;j++){double&A=const_cast<double&>(z[oa[kq]+j*T[kq]+T[kq]-1]),&X=const_cast<double&>(z[ox[kq]+j*T[kq]+T[kq]-1]);if(j!=kq){L+=lam*(A*A+X*X);g[oa[kq]+j*T[kq]+T[kq]-1]+=2*lam*A;g[ox[kq]+j*T[kq]+T[kq]-1]+=2*lam*X;}}}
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

double S(const V&z){double r=0;for(int j=0;j<m;j++)if(j!=kq){double A=z[oa[kq]+j*T[kq]+T[kq]-1],X=z[ox[kq]+j*T[kq]+T[kq]-1];r+=A*A+X*X;}return r;}
int main(int c,char**v){ // infile outfile kq dl seed noise
 ifstream in(v[1]);double f0;in>>m;T.resize(m);for(int&t:T)in>>t;in>>f0;N=0;for(int i=0;i<m;i++){oa.push_back(N);N+=m*T[i];ox.push_back(N);N+=m*T[i];}V z(N);for(double&q:z)in>>q;
 int q=atoi(v[3]);dl=atof(v[4]);mt19937_64 R(atoi(v[5]));normal_distribution<double>nd;double ns=atof(v[6]);for(double&x:z)x+=ns*nd(R);
 int t=T[q];
 // rotate so that last component has least weight: use Jacobi-free random approach: rotate by eigenvectors of A^T A + X^T X
 {vector<V>B(t,V(t,0)),E(t,V(t,0));for(int i=0;i<t;i++)E[i][i]=1;for(int j=0;j<m;j++)if(j!=q)for(int a=0;a<t;a++)for(int b=0;b<t;b++)B[a][b]+=z[oa[q]+j*t+a]*z[oa[q]+j*t+b]+z[ox[q]+j*t+a]*z[ox[q]+j*t+b];
  for(int sw=0;sw<60;sw++)for(int a=0;a<t;a++)for(int b=a+1;b<t;b++){if(fabs(B[a][b])<1e-15)continue;double th=.5*atan2(2*B[a][b],B[a][a]-B[b][b]),C=cos(th),Sn=sin(th);for(int k=0;k<t;k++){double x=B[a][k],y=B[b][k];B[a][k]=C*x+Sn*y;B[b][k]=-Sn*x+C*y;}for(int k=0;k<t;k++){double x=B[k][a],y=B[k][b];B[k][a]=C*x+Sn*y;B[k][b]=-Sn*x+C*y;x=E[a][k];y=E[b][k];E[a][k]=C*x+Sn*y;E[b][k]=-Sn*x+C*y;}}
  int mi=0;for(int a=0;a<t;a++)if(B[a][a]<B[mi][mi])mi=a;swap(E[mi],E[t-1]);
  for(int o:{oa[q],ox[q]})for(int j=0;j<m;j++){V w(t,0);for(int a=0;a<t;a++)for(int k=0;k<t;k++)w[a]+=E[a][k]*z[o+j*t+k];for(int a=0;a<t;a++)z[o+j*t+a]=w[a];}}
 kq=-1;double f=lbfgs(z,40000,1e-16);kq=q;printf("feas %.1e S %.4f\n",f,S(z));
 for(double la:{1e-5,1e-6,1e-7,1e-8,1e-9}){lam=la;for(int r=0;r<8;r++)lbfgs(z,20000,1e-18);double tot,s=S(z);V g(N);tot=fg(z,g);printf("lam %g R %.2e S %.5f\n",la,tot-la*s,s);fflush(stdout);if(s<1e-9)break;}
 // drop and solve with smaller rank
 V y;vector<int>T2=T;T2[q]--;for(int i=0;i<m;i++)for(int o:{oa[i],ox[i]})for(int j=0;j<m;j++)for(int a=0;a<T2[i];a++)y.push_back(z[o+j*T[i]+a]);
 kq=-1;T=T2;oa.clear();ox.clear();N=0;for(int i=0;i<m;i++){oa.push_back(N);N+=m*T[i];ox.push_back(N);N+=m*T[i];}
 for(int r=0;r<5;r++)f=lbfgs(y,40000,1e-15);printf("reduced R %.3e (R/dl^2 %.2e)\n",f,f/dl/dl);ofstream o(v[2]);o.precision(17);o<<m;for(int u:T)o<<" "<<u;o<<" "<<f<<"\n";for(double u:y)o<<u<<" ";
}
