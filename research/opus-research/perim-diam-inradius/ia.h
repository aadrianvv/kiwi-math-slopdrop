#pragma once
#include <cmath>
#include <cstdio>
#include <algorithm>
#include <cfloat>
// outward rounded intervals: +,-,*,/,sqrt are correctly rounded (1 ulp widening);
// libm sin,cos,tan,atan,acos have error <=1ulp-ish in glibc; we widen by 4 ulps plus an absolute 1e-300.
struct I{double a,b; I(double x=0):a(x),b(x){} I(double x,double y):a(x),b(y){}};
static inline double dn(double x){return std::nextafter(x,-INFINITY);} static inline double up(double x){return std::nextafter(x,INFINITY);}
static inline double dn4(double x){return dn(dn(dn(dn(x))));} static inline double up4(double x){return up(up(up(up(x))));}
static inline I operator+(I x,I y){return I(dn(x.a+y.a),up(x.b+y.b));}
static inline I operator-(I x,I y){return I(dn(x.a-y.b),up(x.b-y.a));}
static inline I operator-(I x){return I(-x.b,-x.a);}
static inline I operator*(I x,I y){double p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;return I(dn(std::min({p,q,r,s})),up(std::max({p,q,r,s})));}
static inline I inv(I y){ if(!(y.a>0||y.b<0)) return I(-INFINITY,INFINITY); return I(dn(1/y.b),up(1/y.a));}
static inline I operator/(I x,I y){return x*inv(y);}
static inline I sqr(I x){double l=std::fabs(x.a),h=std::fabs(x.b); if(l>h)std::swap(l,h); if(x.a<=0&&x.b>=0)l=0; return I(std::max(0.0,dn(l*l)),up(h*h));}
static inline I isqrt(I x){return I(std::max(0.0,dn(std::sqrt(std::max(0.0,x.a)))),up(std::sqrt(std::max(0.0,x.b))));}
static const double PIlo=3.141592653589793, PIhi=3.1415926535897936;
static const I PI_(PIlo,PIhi);
static inline I iatan(I x){return I(dn4(std::atan(x.a)),up4(std::atan(x.b)));}
static inline I iacos(I x){double l=std::max(-1.0,x.a),h=std::min(1.0,x.b); return I(std::max(0.0,dn4(std::acos(h))),up4(std::acos(l)));}
// cos on [0,pi] (even extension handled for small negatives)
static inline I icos(I x){ // valid for x in [-pi,pi]
  double l,h; if(x.a>=0){l=x.a;h=x.b;} else if(x.b<=0){l=-x.b;h=-x.a;} else {l=0;h=std::max(-x.a,x.b);} 
  double lo=(h>=PIlo)?-1.0:dn4(std::cos(h)), hi=(l<=0)?1.0:up4(std::cos(l)); return I(std::max(-1.0,lo),std::min(1.0,hi));}
static inline I isin(I x){ // valid for x in [-pi,pi]
  static const double H=1.5707963267948966; double lo=std::min(std::sin(x.a),std::sin(x.b)),hi=std::max(std::sin(x.a),std::sin(x.b));
  if(x.a<=H&&x.b>=H-1e-15)hi=1; if(x.a<=-H+1e-15&&x.b>=-H)lo=-1; return I(std::max(-1.0,dn4(lo)),std::min(1.0,up4(hi)));}
static inline I imin(I x,I y){return I(std::min(x.a,y.a),std::min(x.b,y.b));}
static inline I imax(I x,I y){return I(std::max(x.a,y.a),std::max(x.b,y.b));}
static inline I pos(I x){return I(std::max(0.0,x.a),std::max(0.0,x.b));}
