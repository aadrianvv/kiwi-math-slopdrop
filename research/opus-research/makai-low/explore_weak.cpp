// weak antipodal families with members of real size: member l has vertices p_l, p_l+eps*u_{l,a}; f_ij=0 on A_i, 1 on A_j, in [0,1] elsewhere
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V; int n,m; vector<int>K,op; int NP,N; double eps;
int of(int i,int j){return NP+(j*(j-1)/2+i)*(n+1);}
double fg(const V&z,V&g){fill(g.begin(),g.end(),0);double L=0;
 for(int l=0;l<m;l++){const double*p=&z[op[l]];double r=0;for(int e=0;e<n;e++)r+=p[e]*p[e];if(r>1){L+=(r-1)*(r-1);for(int e=0;e<n;e++)g[op[l]+e]+=4*(r-1)*p[e];}
  for(int a=0;a<K[l];a++)for(int b=0;b<=a;b++){const double*u=p+n*(1+a),*w=p+n*(1+b);double s=a==b?-1:0;for(int e=0;e<n;e++)s+=u[e]*w[e];L+=s*s;for(int e=0;e<n;e++){g[op[l]+n*(1+a)+e]+=2*s*w[e];g[op[l]+n*(1+b)+e]+=2*s*u[e];}}}
 for(int j=1;j<m;j++)for(int i=0;i<j;i++){int o=of(i,j);const double*f=&z[o];double*gf=&g[o];
  for(int l=0;l<m;l++){const double*p=&z[op[l]];double s0=f[n];for(int e=0;e<n;e++)s0+=f[e]*p[e];
   for(int a=0;a<=K[l];a++){double s=s0;if(a)for(int e=0;e<n;e++)s+=eps*f[e]*p[n*a+e];double r=l==i?s:l==j?s-1:s<0?s:s>1?s-1:0;if(r==0)continue;L+=r*r;r*=2;
    gf[n]+=r;double*gp=&g[op[l]];for(int e=0;e<n;e++){gf[e]+=r*(p[e]+(a?eps*p[n*a+e]:0));gp[e]+=r*f[e];if(a)gp[n*a+e]+=r*eps*f[e];}}}}
 return L;}
double dot(const V&a,const V&b){double s=0;for(size_t i=0;i<a.size();i++)s+=a[i]*b[i];return s;}
double lbfgs(V&z,int maxit,double tol){ int N=z.size(),M=60; V g(N),zn(N),gn(N),p(N); double f=fg(z,g); deque<V>S,Y;deque<double>rh; double f0=f;
 for(int it=0;it<maxit;it++){ if(f<tol)break; p=g; vector<double>al(S.size()); for(int k=S.size()-1;k>=0;k--){al[k]=rh[k]*dot(S[k],p);for(int i=0;i<N;i++)p[i]-=al[k]*Y[k][i];}
  double ga=S.empty()?min(1.,1/sqrt(dot(g,g)+1e-300)):1/(rh.back()*dot(Y.back(),Y.back())); for(auto&v:p)v*=ga; for(size_t k=0;k<S.size();k++){double b=rh[k]*dot(Y[k],p);for(int i=0;i<N;i++)p[i]+=S[k][i]*(al[k]-b);}
  double gp=dot(g,p); if(gp<=0){S.clear();Y.clear();rh.clear();p=g;gp=dot(g,g);if(gp<1e-32)break;}
  double st=1,lo=0,hi=1e300,fn=0; for(int k=0;k<40;k++){for(int i=0;i<N;i++)zn[i]=z[i]-st*p[i];fn=fg(zn,gn); if(!(fn<=f-1e-4*st*gp)){hi=st;st=.5*(lo+hi);} else if(-dot(gn,p)<-.9*gp){lo=st;st=hi>1e299?2*st:.5*(lo+hi);} else break;}
  if(!(fn<f)){ if(S.empty())break; S.clear();Y.clear();rh.clear();continue;}
  V s(N),y(N);for(int i=0;i<N;i++){s[i]=zn[i]-z[i];y[i]=gn[i]-g[i];} double sy=dot(s,y); z=zn;g=gn;f=fn; if(sy>1e-300){S.push_back(s);Y.push_back(y);rh.push_back(1/sy);if((int)S.size()>M){S.pop_front();Y.pop_front();rh.pop_front();}}
  if(it%500==499){if(f>f0*0.98)break;f0=f;}
 } return f;}
int main(int c,char**v){double sec=atof(v[1]);int s0=atoi(v[2]);eps=atof(v[3]);n=atoi(v[4]);const char*out=v[5];for(int k=6;k<c;k++)K.push_back(atoi(v[k]));m=K.size();NP=0;for(int k:K){op.push_back(NP);NP+=n*(1+k);}N=NP+m*(m-1)/2*(n+1);
 vector<double>r;double best=1e9;auto T0=chrono::steady_clock::now();for(int s=s0;;s++){mt19937_64 R(s);normal_distribution<double>nd;V z(N);for(int i=0;i<NP;i++)z[i]=nd(R)/sqrt(n);
  for(int j=1;j<m;j++)for(int i=0;i<j;i++){int o=of(i,j);double q=0,mid=0;for(int e=0;e<n;e++){z[o+e]=z[op[j]+e]-z[op[i]+e];q+=z[o+e]*z[o+e];}for(int e=0;e<n;e++){z[o+e]/=q;mid+=z[o+e]*z[op[i]+e];}z[o+n]=-mid;}
  double f=lbfgs(z,20000,1e-22);r.push_back(f);if(f<best){best=f;ofstream o(out);o.precision(17);o<<m<<" "<<n<<" "<<eps<<" "<<f;for(int q:K)o<<" "<<q;o<<"\n";for(double q:z)o<<q<<" ";}
  if(chrono::duration<double>(chrono::steady_clock::now()-T0).count()>sec)break;}
 sort(r.begin(),r.end());int k=r.size();printf("n%d m%d eps%g runs%d best",n,m,eps,k);for(int i=0;i<min(6,k);i++)printf(" %.1e",r[i]);printf(" med %.1e  n(<1e-12)=%d :",r[k/2],(int)(lower_bound(r.begin(),r.end(),1e-12)-r.begin()));for(int q:K)printf(" %d",q);puts("");}
