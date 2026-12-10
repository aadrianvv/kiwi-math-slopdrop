#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int main(){
 int p3[22]={1}; for(int i=1;i<=19;i++)p3[i]=p3[i-1]*3;
 vector<pair<int,int>> pairs;int ix[7][7]={};
 for(int v=1;v<7;v++)for(int u=0;u<v;u++){ix[u][v]=ix[v][u]=pairs.size();pairs.push_back({u,v});}
 vector<array<int,4>> qs;vector<array<int,6>> inds;vector<int> shadow;
 for(int a=0;a<7;a++)for(int b=a+1;b<7;b++)for(int c=b+1;c<7;c++)for(int d=c+1;d<7;d++){
   qs.push_back({a,b,c,d});inds.push_back({ix[a][b],ix[a][c],ix[b][c],ix[a][d],ix[b][d],ix[c][d]});
   int m=0;for(int e:inds.back())m|=1<<e;shadow.push_back(m);
 }
 bool ip4[729]={};
 for(int h=0;h<729;h++){
   int k=h,arc=0,in[4]={},A[4]={-1,-1,-1,-1};
   for(int v=1;v<4;v++)for(int u=0;u<v;u++){
     int b=k%3;k/=3;
     if(b){int s=b==1?u:v,e=b==1?v:u;in[e]++;A[s]=e;arc++;}
   }
   if(arc!=3)continue;
   for(int u=0;u<4;u++)if(in[u]==0){int v=u,seen=0;while(v>=0&&!(seen>>v&1)){seen|=1<<v;v=A[v];}if(seen==15)ip4[h]=true;}
 }
 // Canonicalize six-vertex parents by marking their complete permutation orbit.
 vector<array<int,15>> pos;vector<array<char,15>> flip;
 array<int,6> perm={0,1,2,3,4,5};
 do {
   array<int,15> p;array<char,15> f;
   for(int i=0;i<15;i++){
     auto [u,v]=pairs[i];p[i]=p3[ix[perm[u]][perm[v]]];f[i]=perm[u]>perm[v];
   }
   pos.push_back(p);flip.push_back(f);
 }while(next_permutation(perm.begin(),perm.end()));
 vector<bool> seen(p3[15]);int tri[21]={},cnt=0;unordered_set<U> masks;
 for(int g=0;g<p3[15];g++){
   if(!seen[g]){
     cnt++;
     for(int d=0;d<720;d++){
       int z=0;for(int i=0;i<15;i++){int v=tri[i];if(flip[d][i]&&v)v=3-v;z+=v*pos[d][i];}
       seen[z]=1;
     }
     int sh=0;U m=0;
     for(int j=0;j<35;j++)if(qs[j][3]<6){
       int h=0;for(int e=0;e<6;e++)h+=tri[inds[j][e]]*p3[e];
       if(ip4[h]){m|=U(1)<<j;sh|=shadow[j];}
     }
     for(int t=0;t<p3[6];t++){
       int sm=sh;U tm=m;
       for(int j=0;j<35;j++)if(qs[j][3]==6){
         int h=0;for(int e=0;e<6;e++)h+=tri[inds[j][e]]*p3[e];
         if(ip4[h]){tm|=U(1)<<j;sm|=shadow[j];}
       }
       if(sm==(1<<21)-1)masks.insert(tm);
       for(int i=15;i<21;i++){if(++tri[i]<3)break;tri[i]=0;}
     }
   }
   for(int i=0;i<15;i++){if(++tri[i]<3)break;tri[i]=0;}
 }
 map<int,int> deg;for(U m:masks)deg[__builtin_popcountll(m)]++;
 printf("Unlabeled oriented six-vertex parents: %d; stored exact seven-vertex full-shadow masks: %zu\n",cnt,masks.size());
 for(auto [k,v]:deg)printf("%d edges: %d masks\n",k,v);
 vector<U> vv(masks.begin(),masks.end());
 sort(vv.begin(),vv.end(),[](U a,U b){int x=__builtin_popcountll(a),y=__builtin_popcountll(b);return x==y?a<b:x>y;});
 FILE *f=fopen("04b-directed-p4-seven-masks.txt","w");
 for(U m:vv)fprintf(f,"%llu\n",(unsigned long long)m);
 fclose(f);
}
