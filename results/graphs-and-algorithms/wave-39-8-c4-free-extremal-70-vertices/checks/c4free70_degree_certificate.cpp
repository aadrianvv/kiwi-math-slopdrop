#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <cassert>
using I=int64_t;
struct Bound {
 int n=70,m,q=8,defect;
 std::vector<int> ds;
 std::array<int,70>D{};
 I counts[6]{};
 std::vector<std::array<int,70>> feasible;
 Bound(int M):m(M),defect(n*(n-1)-2*q*2*m+q*(q+1)*n){
  for(int d=0;d<n;d++)if(d!=q&&d!=q+1&&(d-q)*(d-q-1)<=defect)ds.push_back(d);
 }
 static I pairs(I e){return e*(e-1)/2;}
 static I balanced(I h,I e){
   assert(h>0&&e>=0);
   I a=e/h,r=e%h;return h*pairs(a)+r*a;
 }
 void test(){
  ++counts[0];
  I S=0,R=0,T=0,U=0;
  for(int d=0;d<n;d++)if(D[d]){
   if(d<=8)S+=D[d]*d*(9-d);
   if(d>=9)R+=D[d]*(8*d-69+d%2);
   if(d<=7)U+=D[d]*d*(8-d);
   if(d>=10)T+=D[d]*(7*d-69+d%2);
  }
  if(S<R)return;
  ++counts[1];
  if(U<T)return;
  ++counts[2];
  for(int a=1;a<15;a++){
   I lo=0,sl=0,su=0;
   for(int d=0;d<=a;d++){lo+=D[d];sl+=D[d]*d;su+=D[d]*d*(a-d);}
   if(!lo)continue;
   for(int j=std::max(a+1,(n-1)/a+1);j<17;j++){
    I hi=0,sh=0,hodd=0;
    for(int d=j;d<n;d++){hi+=D[d];sh+=D[d]*d;hodd+=D[d]*(d%2);}
    if(!hi)continue;
    I e=std::max(I(0),a*sh-(n-1)*hi+hodd-su);
    if(e>std::min(sh,sl)||balanced(hi,e)>pairs(lo)||balanced(lo,e)>pairs(hi))return;
   }
  }
  ++counts[3];
  for(int a=1;a<16;a++){
   I l=0,Dl=0,V=0;
   for(int d=0;d<=a;d++){l+=D[d];Dl+=D[d]*d;V+=D[d]*d*(a-d);}
   I h=n-l,Dh=2*m-Dl,hodd=0;for(int d=a+1;d<n;d++)hodd+=D[d]*(d%2);
   if(!l||!h)continue;
   I eMin=std::max({I(0),a*Dh-(n-1)*h+hodd-V,Dl-2*pairs(l),Dh-2*pairs(h)});
   I eMax=std::min({Dh,Dl,h*l});
   bool ok=false;
   for(I e=eMin;e<=eMax;e++){
    if((e^Dh)&1)continue;
    if(balanced(h,Dh-e)+balanced(l,e)>pairs(h))continue;
    if(balanced(l,Dl-e)+balanced(h,e)>pairs(l))continue;
    ok=true;break;
   }
   if(!ok)return;
  }
  ++counts[4];
  if(feasible.size()<100) feasible.push_back(D);
 }
 void rec(int i,int a,int b,int cap){
  if(i==int(ds.size())){
   int z=2*m-b-q*(n-a),w=n-a-z;
   if(z<0||w<0)return;
   if(z>cap)return;
   I odd=z;
   for(int d:ds)if(d%2)odd+=D[d];
   if(odd>cap)return;
   D[q]=w;D[q+1]=z;test();return;
  }
  int d=ds[i],c=(d-q)*(d-q-1);
  int max=std::min(n-a,cap/c);
  for(int k=0;k<=max;k++){D[d]=k;rec(i+1,a+k,b+k*d,cap-k*c);}
  D[d]=0;
 }
 void run(){
  rec(0,0,0,defect);
  std::cout<<m<<" edges:";for(int j=0;j<5;j++)std::cout<<" "<<counts[j];std::cout<<"\n";
  for(auto &A:feasible){for(int i=0;i<n;++i)if(A[i])std::cout<<i<<"="<<A[i]<<" ";std::cout<<"\n";}
 }
};
int main(int argc,char**argv){
 for(int i=1;i<argc;++i){ Bound b(std::atoi(argv[i]));b.run(); }
}
