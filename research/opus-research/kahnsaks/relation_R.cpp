// test R_n: (t+1) ext_{t+1}(x)^{-1/n} >= sum_{i=1}^t ext_t(theta_i x)^{-1/n}, x in K_{t+1}(Q), n=|P\Q|
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u; int n,T; u dn[12]; long long cnt=0,bad=0; double worst=1e9; map<string,int> ex;
static map<vector<int>,double> tab[2];
void maps(int t,u Q,map<vector<int>,double>&M){ M.clear(); vector<int> f(n);
  function<void(int)> go=[&](int k){ if(k==n){vector<int> g;for(int i=0;i<n;i++)if(Q>>i&1)g.push_back(f[i]);M[g]+=1;return;}
    int lo=1;for(int j=0;j<k;j++)if(dn[k]>>j&1)lo=max(lo,f[j]); for(int v=lo;v<=t;v++){f[k]=v;go(k+1);} }; go(0);}
void check(){ cnt++; for(u Q=0;Q+1<(1u<<n);Q++){int m=n-__builtin_popcount(Q);
   for(int t=1;t<=T;t++){maps(t,Q,tab[0]);maps(t+1,Q,tab[1]);
     for(auto&e:tab[1]){double s=0;for(int i=1;i<=t;i++){auto y=e.first;for(int&v:y)if(v>i)v--;auto it=tab[0].find(y);s+=pow(it->second,-1.0/m);}
       double g=(t+1)*pow(e.second,-1.0/m)-s; if(g<worst)worst=g; if(g<-1e-9){bad++; if(ex["b"]++<6){printf("FAIL t=%d Q=%x gap=%.6f x=",t,Q,g);for(int v:e.first)printf("%d ",v);for(int i=0;i<n;i++){printf(" %d>{",i);for(int j=0;j<i;j++)if(dn[i]>>j&1)printf("%d,",j);printf("}");}puts("");}}}}}}
void rec(int k,vector<u> ideals){ if(k==n){check();return;} for(u I:ideals){dn[k]=I;vector<u> n2=ideals;for(u J:ideals)if((I&~J)==0)n2.push_back(J|(1u<<k));rec(k+1,n2);}}
int main(int c,char**a){n=atoi(a[1]);T=atoi(a[2]);rec(0,{0});printf("n=%d T=%d posets %lld bad %lld worst %.3g\n",n,T,cnt,bad,worst);}
