#define main main0
#include "engine.cpp"
#undef main
// reads "mode r t1 t2 w": prints rigorous upper bound on a box of half-width w about the point (both duals), and centred verdict
int main(){char m;double r,x,y,w;while(scanf(" %c %lf %lf %lf %lf",&m,&r,&x,&y,&w)==5){MODE=m;Box B{r-w,r+w,x-w,x+w,y-w,y+w};Geo g=geo(r,x,y);double b=1e9;for(int t=0;t<2;t++)b=min(b,ubound(B,center(r,g,t)));double sl=-9;bool c=false;if(m=='A')c=centred(B,center(r,g,1),sl);printf("%.12f %d %.3e\n",b,(int)c,sl);}}
