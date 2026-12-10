#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
struct I {double l,h; I(double x=0):l(x),h(x){} I(double l,double h):l(l),h(h){}};
double down(double x){return std::nextafter(x,-std::numeric_limits<double>::infinity());}
double up(double x){return std::nextafter(x,std::numeric_limits<double>::infinity());}
I operator+(I x,I y){return {down(x.l+y.l),up(x.h+y.h)};}
I operator-(I x,I y){return {down(x.l-y.h),up(x.h-y.l)};}
I operator*(I x,I y){
 double a=x.l*y.l,b=x.l*y.h,c=x.h*y.l,d=x.h*y.h;
 return {down(std::min({a,b,c,d})),up(std::max({a,b,c,d}))};
}
I sq(I x){if(x.l>=0) return {down(x.l*x.l),up(x.h*x.h)};
 if(x.h<=0)return {down(x.h*x.h),up(x.l*x.l)};
 return {0,up(std::max(x.l*x.l,x.h*x.h))};}
bool z(I x){return x.l<=0 && x.h>=0;}
I P(I x){I w=sq(x);return w*(19+w*(-72+72*w));}
I D(I x){I w=sq(x);return x*(38+w*(-288+432*w));}
I DD(I x){I w=sq(x);return 38+w*(-864+2160*w);}
I pt(I x){I c((x.l+x.h)/2);return P(c)+(x-c)*D(x);}
I dt(I x){I c((x.l+x.h)/2);return D(c)+(x-c)*DD(x);}
I F(I x,I y,I px,I py){return 11*sq(y-x)+16*sq(py-px)-11;}
int cap(I x,I y,I px,I py,I dy,I ddy){
 if(!z(22*(y-x)+32*(py-px)*dy))return 1;
 if(!z(22+32*(sq(dy)+(py-px)*ddy)))return 2;
 return 4; // enough for a degree-three peeling test; no root bound asserted
}
int main(int argc,char **argv){
 int N=argc>1?atoi(argv[1]):2048;
 assert(N>0&&(N&(N-1))==0);
 std::vector<I>X,PX,DX,DDX;
 for(int i=0;i<N;i++){I x(-1+2.*i/N,-1+2.*(i+1)/N);X.push_back(x);PX.push_back(pt(x));DX.push_back(dt(x));DDX.push_back(DD(x));}
 std::vector<std::vector<int>> adj(N);
 std::vector<I> yy(2*N),pyy(2*N);
 for(int j=0;j<N;j++){yy[N+j]=X[j];pyy[N+j]=PX[j];}
 for(int a=N-1;a>0;a--){
   yy[a]=I(yy[2*a].l,yy[2*a+1].h);
   pyy[a]=I(std::min(pyy[2*a].l,pyy[2*a+1].l),std::max(pyy[2*a].h,pyy[2*a+1].h));
 }
 for(int i=0;i<N;i++){
   auto f=[&](auto &self,int a)->void{
     if(!z(F(X[i],yy[a],PX[i],pyy[a])))return;
     if(a>=N){adj[i].push_back(a-N);return;}
     self(self,2*a);self(self,2*a+1);
   };
   f(f,1);
 }
 std::vector<char> on(N,1);
 for(int r=0;;r++){
  std::vector<char> nxt=on; int total=0,before=0;
  for(int i=0;i<N;i++)if(on[i]){
   before++;int d=0,j0=-2,last=-2;
   auto flush=[&](){
    if(j0<0)return;
    I y(X[j0].l,X[last].h);
    d+=cap(X[i],y,PX[i],pt(y),dt(y),DD(y));
   };
   for(int j:adj[i])if(on[j]){
    if(j!=last+1){flush();j0=j;}
    last=j;
   }
   flush();
   if(d<=3)nxt[i]=0;else total++;
  }
  std::cout<<r<<": "<<before<<" -> "<<total<<"\n";
  if(total==0)return 0;
  if(total==before)return 1;
  on=std::move(nxt);
 }
}
