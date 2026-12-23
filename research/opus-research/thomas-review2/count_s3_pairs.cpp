// Closed Aut(Q,<)-invariant subgroups E of S_3^{[Q]^2} (N=2, nonabelian): exact traces on W=4 points, i.e. subgroups of S_3^6 (46656 elements).
// Generators: elements canonical over s points (s<=1 exhaustive, s>=2 random dense/sparse); then closure under joins.
#include <bits/stdc++.h>
using namespace std; const int W=4,D=6,NN=46656; typedef bitset<NN> G; int M[6][6]; int dig[NN][D]; int P6[D];
int mulc(int a,int b){int r=0;for(int i=0;i<D;i++)r+=M[dig[a][i]][dig[b][i]]*P6[i];return r;}
G gen(const vector<int>&gs){G g;g[0]=1;vector<int> el{0},used;for(int x:gs){if(g[x])continue;used.push_back(x);
   for(size_t i=0;i<el.size();i++)for(int y:used){int z=mulc(el[i],y);if(!g[z]){g[z]=1;el.push_back(z);}} if((int)el.size()==NN)break;}return g;}
vector<int> gensOf(const G&g){vector<int> r;for(int i=1;i<NN;i++)if(g[i])r.push_back(i);return r;}
int main(int c,char**a){int S=atoi(a[1]),R=atoi(a[2]);int p[6][3];int q[3]={0,1,2};int k=0;do{for(int i=0;i<3;i++)p[k][i]=q[i];k++;}while(next_permutation(q,q+3));
 for(int i=0;i<6;i++)for(int j=0;j<6;j++)for(int l=0;l<6;l++){bool ok=1;for(int x=0;x<3;x++)ok&=p[l][x]==p[i][p[j][x]];if(ok)M[i][j]=l;}
 P6[0]=1;for(int i=1;i<D;i++)P6[i]=P6[i-1]*6;for(int x=0;x<NN;x++)for(int i=0;i<D;i++)dig[x][i]=x/P6[i]%6; mt19937_64 rnd(3);
 auto less=[](const G&x,const G&y){return memcmp(&x,&y,sizeof(G))<0;}; set<G,decltype(less)> cyc(less),all(less); G tr;tr[0]=1; map<G,vector<int>,decltype(less)> small(less); set<vector<int>> done;
 for(int s=0;s<=S;s++){int Q=2*s+1;map<pair<int,int>,int> id;for(int j=0;j<Q;j++)for(int i=0;i<=j;i++)if(!(i==j&&i%2)){int z=id.size();id[{i,j}]=z;}int d=id.size();
  vector<array<int,D>> pl;vector<int> e(W);function<void(int,int)> rec=[&](int k,int st){if(k==W){array<int,D> w;int t=0;for(int j=0;j<W;j++)for(int i=0;i<j;i++)w[t++]=id[{e[i],e[j]}];pl.push_back(w);return;}for(int x=st;x<Q;x++){if(k&&x==e[k-1]&&x%2)continue;e[k]=x;rec(k+1,x);}};rec(0,0);
  long tot=1;for(int i=0;i<d&&tot<1000000;i++)tot*=6; long cnt=s<=1?tot:R; size_t bef=cyc.size();
  for(long t=0;t<cnt;t++){vector<int> y(d);if(s<=1){long z=t;for(int i=0;i<d;i++){y[i]=z%6;z/=6;}}else if(t%3==0)for(int&x:y)x=rnd()%6;else if(t%3==1){int z=1+rnd()%3;while(z--)y[rnd()%d]=rnd()%6;}else{int m=rnd()%3;static const int sub[3][3]={{0,3,4},{0,1,1},{0,2,2}};for(int&x:y)x=sub[m][rnd()%3];}
   vector<int> gs;for(auto&w:pl){int v=0;for(int i=0;i<D;i++)v+=y[w[i]]*P6[i];if(v)gs.push_back(v);}sort(gs.begin(),gs.end());gs.erase(unique(gs.begin(),gs.end()),gs.end());if(!done.insert(gs).second)continue;G g=gen(gs);if(cyc.insert(g).second)small[g]=gs;}
  if(cyc.size()!=bef||s==0){all.clear();all.insert(tr);vector<pair<G,vector<int>>> fr{{tr,{}}};while(fr.size()){vector<pair<G,vector<int>>> nf;for(auto&x:fr)for(auto&g:cyc){if((g&~x.first).none())continue;vector<int> u=x.second;auto&h=small[g];u.insert(u.end(),h.begin(),h.end());G j=gen(u);if(all.insert(j).second)nf.push_back({j,u});}fr=nf;}}
  printf("canonical over <=%d points (%s): %zu one-generator, %zu closed subgroups\n",s,s<=1?"all":"sample",cyc.size(),all.size());fflush(stdout);} }
