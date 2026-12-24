// Exact polynomial identity certificate for the proposed q(r,t) via a rational
// stereographic orthonormal frame. Uses GMP. No interpolation or sampling.
#include <gmpxx.h>
#include <vector>
#include <array>
#include <iostream>
#include <fstream>
#include <algorithm>
using Z=mpz_class; using C=std::pair<Z,Z>;
struct L{int rad; std::vector<C> c;};
Z pw(const Z&x,unsigned n){Z r;mpz_pow_ui(r.get_mpz_t(),x.get_mpz_t(),n);return r;}
L con(Z x){return {0,{{x,0}}};}
L scale(L a,const Z&k){for(auto &u:a.c){u.first*=k;u.second*=k;}return a;}
L add(const L&a,const L&b){int d=std::max(a.rad,b.rad);L r{d,std::vector<C>(2*d+1)}; for(auto s:{&a,&b})for(int i=0;i<(int)s->c.size();++i){auto &v=r.c[i+d-s->rad];v.first+=s->c[i].first;v.second+=s->c[i].second;}return r;}
L mul(const L&a,const L&b){int d=a.rad+b.rad;L r{d,std::vector<C>(2*d+1)};for(int i=0;i<(int)a.c.size();++i)for(int j=0;j<(int)b.c.size();++j){const auto&u=a.c[i];const auto&v=b.c[j];if((u.first==0&&u.second==0)||(v.first==0&&v.second==0))continue;r.c[i+j].first+=u.first*v.first-u.second*v.second;r.c[i+j].second+=u.first*v.second+u.second*v.first;}return r;}
std::vector<L> powers(const L&a,int n){std::vector<L>r{con(1)};for(int i=1;i<=n;++i)r.push_back(mul(r.back(),a));return r;}
C coef(const L&a,int m){if(m>a.rad||-m>a.rad)return {0,0};return a.c[a.rad+m];}
const std::vector<std::array<int,3>> f={{0,1,-6249},{0,2,631},{0,3,9594},{0,4,-6558},{1,0,-33318},{1,1,73021},{1,2,-20151},{1,3,-25018},{2,0,169303},{2,1,-268088},{2,2,69638},{3,0,-418243},{3,1,398904},{3,2,-67179},{4,0,551241},{4,1,-215909},{5,0,-372659},{6,0,101677}};
struct Term{int i,j; Z a,b;};
const Z W=Z(4)*12*20*28*36*44, MC=Z(1000)*pw(2,30);
Z weight(int m){switch(m%4){case 0:return 3*m*m*W/2;case 1:return -(m-1)*(W/(2*(m+1)));case 2:return (4-m*m)*W/2;default:return -(m+1)*(W/(2*(m-1)));}}
Z bound(const std::vector<Term>&c,const Z&common){
 // l1-norm upper bounds: C_k <=10, 2N_k <=6, 2D<=6.
 Z R=91296,T=27000000,Rp=216000,Tp=97200000,F=0,A=0;
 for(auto [i,j,a]:f){int e=24-4*i-6*j;if(e<0)throw 1;Z k=abs(a)*pw(2,6-i)*pw(6,e);F+=k*pw(R,i)*pw(T,j);if(i)A+=k*i*pw(R,i-1)*Rp*pw(T,j);if(j)A+=k*j*pw(R,i)*pw(T,j-1)*Tp;}
 Z left=0,right=0;for(int m=3;m<=24;++m)left+=4*abs(weight(m))*pw(m%2?A:F,2);left*=common;
 for(const auto &[i,j,a,b]:c){if(2*i+3*j>24)throw 1;right+=abs(a)*(common/(b*pw(2,i)))*pw(3,48-4*i-6*j)*pw(810,i)*pw(19683,j);}
 right*=W*MC*MC;return left+right;
}
Z evaluate(const Z&p,const Z&q,const std::vector<Term>&c,const Z&common){
 Z pp=p*p,qq=q*q,D=1+pp+qq;std::array<Z,3>N={2*p,2*q,1-pp-qq},E={1-pp+qq,-2*p*q,-2*p},G={-2*p*q,1+pp-qq,-2*q};
 std::array<L,3>X,S,Dx;for(int k=0;k<3;++k){X[k]={1,{{E[k],G[k]},{0,0},{E[k],-G[k]}}};S[k]=mul(X[k],X[k]);Dx[k]=scale(X[k],4*N[k]);}
 L R=con(-pw(2*D,4)),Rp=con(0),T=scale(mul(mul(S[0],S[1]),S[2]),27),Tp=con(0);
 for(int k=0;k<3;++k){R=add(R,scale(mul(S[k],S[k]),3));Rp=add(Rp,scale(mul(S[k],Dx[k]),6));Tp=add(Tp,scale(mul(mul(Dx[k],S[(k+1)%3]),S[(k+2)%3]),27));}
 auto RR=powers(R,6),TT=powers(T,4);L F=con(0),A=con(0);
 for(auto [i,j,a]:f){Z k=a*pw(2,6-i)*pw(2*D,24-4*i-6*j);F=add(F,scale(mul(RR[i],TT[j]),k));if(i)A=add(A,scale(mul(mul(RR[i-1],Rp),TT[j]),k*i));if(j)A=add(A,scale(mul(mul(RR[i],TT[j-1]),Tp),k*j));}
 Z left=0;for(int m=3;m<=24;++m){auto [a,b]=coef(m%2?A:F,m);left+=4*(a*a+b*b)*weight(m);}left*=common;
 Z normalR=3*(pw(N[0],4)+pw(N[1],4)+pw(N[2],4))-pw(D,4),normalT=27*pw(N[0]*N[1]*N[2],2),right=0;
 for(const auto &[i,j,a,b]:c)right+=a*(common/(b*pw(2,i)))*pw(D,48-4*i-6*j)*pw(normalR,i)*pw(normalT,j);
 right*=W*MC*MC;return left-right;
}
int main(int argc,char**argv){if(argc<2)return 2;std::ifstream in(argv[1]);std::vector<Term>c;Term x;Z common=1;while(in>>x.i>>x.j>>x.a>>x.b){c.push_back(x);Z d=x.b*pw(2,x.i);mpz_lcm(common.get_mpz_t(),common.get_mpz_t(),d.get_mpz_t());}if(c.size()!=61)return 2;
 if(evaluate(2,3,c,common)!=0){std::cerr<<"small exact test failed\n";return 1;}std::cout<<"small exact test passed\n"<<std::flush;
 Z N=bound(c,common);unsigned d=mpz_sizeinbase(N.get_mpz_t(),2)+2;Z B=pw(2,d);std::cout<<"rigorous coefficient l1 bound bits="<<d-2<<" base bits="<<d<<" total degree <=96; checking packed polynomial\n"<<std::flush;
 if(argc>2)return 0;Z result=evaluate(B,pw(B,97),c,common);if(result!=0){std::cerr<<"nonzero packed identity\n";return 1;}std::cout<<"packed integer exactly zero: polynomial identity follows\n";}
