#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){int n=atoi(v[1]);double T=atof(v[2]);mt19937_64 R(atoi(v[3]));int st=atoi(v[4]);int N=n*n;uniform_real_distribution<double>U(0,1);
 vector<array<int,4>>nb(N);for(int i=0;i<n;i++)for(int j=0;j<n;j++)nb[i*n+j]={((i+1)%n)*n+j,((i+n-1)%n)*n+j,i*n+(j+1)%n,i*n+(j+n-1)%n};
 vector<double>L(N);auto dist=[&](int a,int b){int d=abs(a/n-b/n),e=abs(a%n-b%n);d=min(d,n-d);e=min(e,n-e);return pair<int,int>(max(d,e),d+e);};
 for(int k=0;k<N;k++)L[k]=1.0/(2+dist(0,k).second)+1e-9*U(R);L[0]=.99; if(st){int q=st==1?2:(n/2)*n+n/2;L[q]=.995;} // st1: near start (distance 2) st2: antipodal
 auto pk=[&](int a){for(int b:nb[a])if(L[b]>=L[a])return false;return true;};
 set<int>P;for(int k=0;k<N;k++)if(pk(k))P.insert(k);
 vector<double>H(n/2+1,0);double n1=0,n2=0;long sweeps=T*1e6/N;double cor=0;
 for(long s=0;s<sweeps;s++){for(int k=0;k<N;k++){int a=R()%N;double o=L[a];int bef=pk(a);int cb=bef;bool pb[4];for(int i=0;i<4;i++){pb[i]=pk(nb[a][i]);cb+=pb[i];}
   double u;if(R()&1)u=U(R);else{u=o+(U(R)-.5)*4/n;if(u<=0||u>=1)continue;}L[a]=u;int af=pk(a),ca=af;bool pa[4];for(int i=0;i<4;i++){pa[i]=pk(nb[a][i]);ca+=pa[i];}
   int h=P.size()+ca-cb;if(h<1||h>2){L[a]=o;continue;}
   if(bef&&!af)P.erase(a);if(af&&!bef)P.insert(a);for(int i=0;i<4;i++){if(pb[i]&&!pa[i])P.erase(nb[a][i]);if(pa[i]&&!pb[i])P.insert(nb[a][i]);}}
  if(s>sweeps/5){if(P.size()==2){n2++;H[dist(*P.begin(),*P.rbegin()).first]++;}else n1++;}}
 printf("n=%d start%d p2/(N p1)=%.4g frac by maxdist:",n,st,n1?n2/n1/N:-1.);double tot=accumulate(H.begin(),H.end(),0.);for(double h:H)printf(" %.3f",h/tot);puts("");}
