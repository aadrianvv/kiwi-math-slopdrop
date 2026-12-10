#include<bits/stdc++.h>
using namespace std;
constexpr int N=7,Q=N*(N-1)/2;
int U[Q],V[Q], P[N][N];
struct Tree{array<uint8_t,Q>d;uint32_t w;};
vector<Tree>T; unordered_map<uint64_t,bool> cache; long long calls=0;
bool play(const vector<int>&s, int k, uint64_t state){
 auto q0=cache.find(state);if(q0!=cache.end())return q0->second;
 calls++;
 uint32_t w=(1u<<Q)-1;
 for(int i:s){w&=T[i].w;if(!w)break;}
 if(w)return true;
 if(!k)return false;
 array<int,Q> qcol; for(int p=0;p<Q;p++)qcol[p]=(state>>(p*3))&7;
 auto twins=[&](int a,int b){for(int c=0;c<N;c++)if(c!=a&&c!=b&&qcol[P[a][c]]!=qcol[P[b][c]])return false;return true;};
 vector<vector<int>> orbit;int grp[N];
 for(int i=0;i<N;i++){int j=0;for(;j<(int)orbit.size();j++)if(twins(orbit[j][0],i))break;
  if(j==(int)orbit.size())orbit.push_back({});orbit[j].push_back(i);grp[i]=j;}
 struct Opt {int id,maxpart;array<vector<int>,N> parts;};
 vector<Opt> cand;
 for(int p=0;p<Q;p++){
  if(qcol[p])continue;int a=U[p],b=V[p];int g=grp[a],h=grp[b];
  if(g!=h){if(a!=orbit[g][0]||b!=orbit[h][0])continue;}
  else if(a!=orbit[g][0]||b!=orbit[g][1])continue;
  Opt o;o.id=p;o.maxpart=0;
  for(int i:s)o.parts[T[i].d[p]].push_back(i);
  for(auto &t:o.parts)o.maxpart=max(o.maxpart,(int)t.size());
  if(o.maxpart!=(int)s.size())cand.push_back(std::move(o));
 }
 sort(cand.begin(),cand.end(),[](auto &a,auto &b){return a.maxpart<b.maxpart;});
 for(auto &o:cand){vector<int> b;
  for(int j=1;j<N;j++)if(!o.parts[j].empty())b.push_back(j);
  sort(b.begin(),b.end(),[&](int a,int b){return o.parts[a].size()>o.parts[b].size();});
  bool ok=true;
  for(int j:b)if(!play(o.parts[j],k-1,state | ((uint64_t)j<<(3*o.id)))){ok=false;break;}
  if(ok){cache.emplace(state,true);return true;}
 }
 cache.emplace(state,false);return false;
}
int main(int argc,char**argv){
 for(int i=0,p=0;i<N;i++)for(int j=i+1;j<N;j++,p++){P[i][j]=P[j][i]=p;U[p]=i;V[p]=j;}
 int all=1;for(int i=0;i<N-2;i++)all*=N;
 vector<int> first[N]; 
 for(int q=0;q<all;q++){
  int x=q,p[N-2];int degree[N];fill_n(degree,N,1);
  for(int i=0;i<N-2;i++){p[i]=x%N;x/=N;++degree[p[i]];}
  vector<int>a[N]; auto add=[&](int i,int j){a[i].push_back(j);a[j].push_back(i);};
  for(int z:p){int i=find(degree,degree+N,1)-degree;add(i,z);--degree[i];--degree[z];}
  int i=find(degree,degree+N,1)-degree,j=find(degree+i+1,degree+N,1)-degree;add(i,j);
  Tree t;int diam=0;
  for(int i=0;i<N;i++){
   int bfs[N],d[N],r=0,w=0;fill_n(d,N,-1);d[i]=0;bfs[w++]=i;
   while(r<w){int j=bfs[r++];for(int z:a[j])if(d[z]<0){d[z]=d[j]+1;bfs[w++]=z;}}
   for(int j=i+1;j<N;j++){t.d[P[i][j]]=d[j];diam=max(diam,d[j]);}
  }
  t.w=0;for(int p=0;p<Q;p++)if(t.d[p]==diam)t.w|=1u<<p;
  first[t.d[0]].push_back(q);T.push_back(t);
 }
 for(int budget=argc>1?atoi(argv[1]):2*N-6;budget<=2*N-4;budget++){
  bool ok=true;cache.clear();calls=0;
  for(int f=1;f<N;f++){bool b=play(first[f],budget-1,f);cout<<budget<<" "<<f<<" "<<first[f].size()<<" "<<b<<" "<<calls<<" "<<cache.size()<<endl;ok&=b;}
  if(ok)break;
 }
}
