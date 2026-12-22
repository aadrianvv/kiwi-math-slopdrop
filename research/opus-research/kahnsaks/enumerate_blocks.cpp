// p_k = (#weakly monotone surjections P->[k]) / (#surjections n->k) nonincreasing?
// g_d = h*_d(P)/Eulerian(n,d) nonincreasing?   Omega(t)=sum_d h_d C(t+n-1-d,n)
#include <bits/stdc++.h>
using namespace std; typedef __int128 L; typedef unsigned int u;
int n; long long cnt=0,bp=0,bg=0; u dn[12]; map<string,int> ex; L C[40][40],sur[12],eul[12];
void pr(const char*s,int k){ if(ex[s]++<4){printf("%s k=%d:",s,k);for(int i=0;i<n;i++){printf(" %d>{",i);for(int j=0;j<i;j++)if(dn[i]>>j&1)printf("%d,",j);printf("}");}puts("");fflush(stdout);} }
void check(vector<u> id){cnt++;sort(id.begin(),id.end());int m=id.size();vector<L> v(m,0);v[0]=1;L e[12]={0};
  vector<L> om(n+2);
  for(int k=1;k<=n;k++){vector<L> w(m,0);for(int i=0;i<m;i++)for(int j=0;j<i;j++)if(!(id[j]&~id[i]))w[i]+=v[j];v=w;e[k]=v[m-1];}
  for(int k=1;k<n;k++)if(e[k+1]*sur[k]>e[k]*sur[k+1]){bp++;pr("pk",k);break;}
  for(int t=1;t<=n;t++){om[t]=0;for(int k=1;k<=min(t,n);k++)om[t]+=e[k]*C[t][k];}
  L h[12]; for(int d=0;d<n;d++){h[d]=0;for(int j=0;j<=d;j++)h[d]+=((j&1)?-1:1)*C[n+1][j]*om[d+1-j>0?d+1-j:0]*(d+1-j>0);}
  for(int d=0;d+1<n;d++)if(h[d+1]*eul[d]>h[d]*eul[d+1]){bg++;pr("gd",d);break;}
}
void rec(int k,vector<u> ideals){ if(k==n){check(ideals);return;}
  for(u I:ideals){dn[k]=I; vector<u> n2=ideals; for(u J:ideals)if((I&~J)==0)n2.push_back(J|(1u<<k)); rec(k+1,n2);} }
int main(int c,char**a){n=atoi(a[1]);for(int i=0;i<40;i++){C[i][0]=1;for(int j=1;j<40;j++)C[i][j]=i?C[i-1][j-1]+C[i-1][j]:0;}
  auto pw=[&](int b){L r=1;for(int i=0;i<n;i++)r*=b;return r;};
  for(int k=1;k<=n;k++){sur[k]=0;for(int j=0;j<k;j++)sur[k]+=((j&1)?-1:1)*C[k][j]*pw(k-j);}
  for(int d=0;d<n;d++){eul[d]=0;for(int j=0;j<=d;j++)eul[d]+=((j&1)?-1:1)*C[n+1][j]*pw(d+1-j);}
  rec(0,{0});printf("n=%d %lld fail pk %lld gd %lld\n",n,cnt,bp,bg);}
