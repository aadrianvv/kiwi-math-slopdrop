// counts orderings (top-down) with peaks subset {o,z}; prints Z({o,z}) - and f(z)=exactly {o,z}; doubles
#include <bits/stdc++.h>
using namespace std; int main(int c,char**v){int a=atoi(v[1]),b=atoi(v[2]);bool tor=atoi(v[3]);int N=a*b;vector<unsigned>nb(N,0);
auto id=[&](int i,int j){return i*b+j;};
for(int i=0;i<a;i++)for(int j=0;j<b;j++){int d[4][2]={{1,0},{-1,0},{0,1},{0,-1}};for(auto&e:d){int x=i+e[0],y=j+e[1];if(tor){x=(x+a)%a;y=(y+b)%b;}else if(x<0||y<0||x>=a||y>=b)continue;if(id(x,y)!=id(i,j))nb[id(i,j)]|=1u<<id(x,y);}}
int o=c>4?atoi(v[4]):0; vector<double>W(1u<<N);
auto Z=[&](unsigned S){ // number of orderings with peaks subset S
 fill(W.begin(),W.end(),0);W[0]=1;double r=0;unsigned full=(N==32)?~0u:(1u<<N)-1;
 for(unsigned s=0;;s++){double w=W[s];if(w){unsigned t=~s&full;while(t){int k=__builtin_ctz(t);t&=t-1;if((nb[k]&s)||((S>>k)&1))W[s|1u<<k]+=w;}}if(s==full)break;}
 return W[full];};
double g=Z(1u<<o);printf("g=%.17g\n",g);
for(int i=0;i<(tor?a/2+1:a);i++){for(int j=0;j<(tor?b/2+1:b);j++){int z=id(i,j);if(z==o){printf("%12s ","*");continue;}double q=Z(1u<<o|1u<<z);double gz=tor?g:Z(1u<<z);printf("%12.5f ",(q-g-gz)/g);fflush(stdout);}puts("");}
}
