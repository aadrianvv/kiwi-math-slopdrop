#include <bits/stdc++.h>
using namespace std;
struct Pool {
 vector<int> p, idx;
 Pool(int n):idx(n,-1){}
 void set(int i, bool yes) {
  if(yes&&idx[i]<0){idx[i]=p.size();p.push_back(i);}
  if(!yes&&idx[i]>=0){int k=idx[i],j=p.back();p[k]=j;idx[j]=k;p.pop_back();idx[i]=-1;}
 }
};
int main(){
 mt19937_64 gen(340126); uniform_real_distribution<double> U(0,1);
 double tt[3]={.1,.5,1};
 int reps=128, n=4096;
 for(double q:{.10,.05,.025}){
  double mean[3]={}, sq[3]={};
  for(int rep=0;rep<reps;rep++){
   vector<int> a(n,1);
   Pool B(n),D(n);
   auto mod=[&](int i){return (i+n)&(n-1);};
   auto fix=[&](int i){bool fac=a[mod(i-1)]||a[mod(i+1)];B.set(i,fac&&!a[i]);D.set(i,fac&&a[i]);};
   for(int i=0;i<n;i++)fix(i);
   int cnt=n,j=0; double t=0;
   while(j<3){
    double b=q*B.p.size(),z=b+(1-q)*D.p.size(); t-=log(1-U(gen))/z;
    while(j<3 && t>=tt[j]/(q*q*q)){double d=cnt/(n*q);mean[j]+=d;sq[j]+=d*d;j++;}
    if(j==3)break;
    bool birth=U(gen)*z<b;
    vector<int>& v=birth?B.p:D.p;
    int i=v[uniform_int_distribution<int>(0,v.size()-1)(gen)];
    a[i]=birth;cnt+=birth?1:-1;fix(i);fix(mod(i-1));fix(mod(i+1));
   }
  }
  for(int j=0;j<3;j++){
   double m=mean[j]/reps,se=sqrt((sq[j]/reps-m*m)/(reps-1));
   double th=exp(-tt[j]/4)/sqrt(acos(-1)*tt[j])+.5*(1+erf(sqrt(tt[j])/2));
   cout<<q<<" "<<tt[j]<<" "<<m<<" +/- "<<se<<" limit "<<th<<endl;
  }
 }
}
