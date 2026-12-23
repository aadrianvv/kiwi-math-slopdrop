// universal search: slices V_i[j,l]=alpha_ij . X_i[l], rank t_i, V_i[j]+V_j[i]=1, entries in [dl,1-dl] off the ends
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V; int m; vector<int>T,oa,ox; int N; double dl=0;
double fg(const V&z,V&g){fill(g.begin(),g.end(),0);double L=0;
 for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){const double*a=&z[oa[i]+j*T[i]],*b=&z[oa[j]+i*T[j]];double*ga=&g[oa[i]+j*T[i]],*gb=&g[oa[j]+i*T[j]];
  for(int l=0;l<m;l++){const double*x=&z[ox[i]+l*T[i]],*y=&z[ox[j]+l*T[j]];double p=0,q=0;if(l!=i)for(int e=0;e<T[i];e++)p+=a[e]*x[e];if(l!=j)for(int e=0;e<T[j];e++)q+=b[e]*y[e];
   double r=p+q-1,dp=2*r,dq=2*r;L+=r*r; if(l!=i&&l!=j){double u=max(dl-p,0.),w=max(p-1+dl,0.);L+=u*u+w*w;dp+=2*(w-u);u=max(dl-q,0.),w=max(q-1+dl,0.);L+=u*u+w*w;dq+=2*(w-u);}
   if(l!=i){double*gx=&g[ox[i]+l*T[i]];for(int e=0;e<T[i];e++){ga[e]+=dp*x[e];gx[e]+=dp*a[e];}}
   if(l!=j){double*gy=&g[ox[j]+l*T[j]];for(int e=0;e<T[j];e++){gb[e]+=dq*y[e];gy[e]+=dq*b[e];}}}}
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
int main(int c,char**v){ // args: secs seed dl out t1 t2 ...
 double sec=atof(v[1]);int s0=atoi(v[2]);dl=atof(v[3]);const char*out=v[4];for(int k=5;k<c;k++)T.push_back(atoi(v[k]));m=T.size();N=0;for(int i=0;i<m;i++){oa.push_back(N);N+=m*T[i];ox.push_back(N);N+=m*T[i];}
 double kr=0;for(int q:T)kr+=pow(2.,-q);
 vector<double>r;double best=1e9;auto TT=chrono::steady_clock::now();for(int s=s0;;s++){mt19937_64 R(s);normal_distribution<double>nd;V z(N);for(int i=0;i<m;i++){double sc=pow(T[i],-.25)*.8;for(int k=0;k<2*m*T[i];k++)z[oa[i]+k]=sc*nd(R);}
  double f=lbfgs(z,20000,1e-14);r.push_back(f);if(f<best){best=f;ofstream o(out);o.precision(17);o<<m;for(int q:T)o<<" "<<q;o<<" "<<f<<"\n";for(double q:z)o<<q<<" ";} if(f<1e-13)break;if(chrono::duration<double>(chrono::steady_clock::now()-TT).count()>sec)break;}
 sort(r.begin(),r.end());int k=r.size();printf("kraft %.4f m%d dl%g runs%d best %.2e %.2e %.2e med %.2e :",kr,m,dl,k,r[0],r[min(1,k-1)],r[min(2,k-1)],r[k/2]);for(int q:T)printf(" %d",q);puts("");}
