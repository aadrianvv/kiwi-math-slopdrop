#include <bits/stdc++.h>
using namespace std;
struct T {array<int,5>s;array<int,3> c;int h;};
bool modarc(int a,int b){return (b-a+5)%5==1;}
bool rootpath(const array<int,3>&g,const array<int,3>&v,const array<int,3>&s){
 bool arc[4][4]={};int in[4]={}, out[4]={},n=0;
 for(int i=0;i<3;i++){
  if(s[i]==1)arc[3][i]=true;
  if(s[i]==2)arc[i][3]=true;
  for(int j=0;j<3;j++)if(i!=j)
   arc[i][j]=(g[i]!=g[j])?modarc(g[i],g[j]):modarc(v[i],v[j]);
 }
 for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(arc[i][j]){n++;in[j]++;out[i]++;}
 if(n!=3)return false;
 for(int i=0;i<4;i++)if(!in[i]){
  int u=i,seen=0;
  while(u>=0&&!(seen>>u&1)){
   seen|=1<<u;int v=-1;
   for(int j=0;j<4;j++)if(arc[u][j])v=j;
   u=v;
  }
  if(seen==15)return true;
 }
 return false;
}
int main(){
 vector<T> ts;vector<array<int,3>> hs;
 for(int id=0;id<243;id++){
   int u=id;T t{};for(int &x:t.s){x=u%3;u/=3;t.c[x]++;}
   auto p=t.s;bool rep=true;
   for(int i=0;i<4;i++){rotate(p.begin(),p.begin()+1,p.end());if(p<t.s){rep=false;break;}}
   if(!rep)continue;
   if(find(hs.begin(),hs.end(),t.c)==hs.end())hs.push_back(t.c);
   t.h=find(hs.begin(),hs.end(),t.c)-hs.begin();
   ts.push_back(t);
 }
 int N=ts.size(),H=hs.size();
 int same[51]={},rep[5][51][21]={};
 int dist[5][5][5][21][21][21]={};
 assert(N==51&&H==21);
 for(int i=0;i<N;i++){
  auto &s=ts[i].s;
  for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)for(int c=b+1;c<5;c++)
   same[i]+=rootpath({0,0,0},{a,b,c},{s[a],s[b],s[c]});
  for(int diff=1;diff<5;diff++)for(int j=0;j<H;j++)
   for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)for(int z=0;z<3;z++)
    if(rootpath({0,0,diff},{a,b,0},{s[a],s[b],z}))rep[diff][i][j]+=hs[j][z];
 }
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)for(int l=j+1;l<5;l++)
  for(int a=0;a<H;a++)for(int b=0;b<H;b++)for(int c=0;c<H;c++)
   for(int q=0;q<3;q++)for(int r=0;r<3;r++)for(int s=0;s<3;s++)
    if(rootpath({i,j,l},{0,0,0},{q,r,s}))dist[i][j][l][a][b][c]+=hs[a][q]*hs[b][r]*hs[c][s];
 auto both=[&](int i,int j,int a,int b){return rep[(j-i+5)%5][a][ts[b].h]+rep[(i-j+5)%5][b][ts[a].h];};
 auto D=[&](int i,int j,int k,int a,int b,int c){return dist[i][j][k][ts[a].h][ts[b].h][ts[c].h];};
 int best=-1;unsigned long long count=0;set<array<int,5>> maxTypes;
 for(int a=0;a<N;a++)for(int b=0;b<N;b++)for(int c=0;c<N;c++){
  int x=same[a]+same[b]+same[c]+both(0,1,a,b)+both(0,2,a,c)+both(1,2,b,c)+D(0,1,2,a,b,c);
  int dpre[51],epre[51];
  for(int z=0;z<N;z++){
   dpre[z]=same[z]+both(0,3,a,z)+both(1,3,b,z)+both(2,3,c,z)+D(0,1,3,a,b,z)+D(0,2,3,a,c,z)+D(1,2,3,b,c,z);
   epre[z]=same[z]+both(0,4,a,z)+both(1,4,b,z)+both(2,4,c,z)+D(0,1,4,a,b,z)+D(0,2,4,a,c,z)+D(1,2,4,b,c,z);
  }
  for(int d=0;d<N;d++)for(int e=0;e<N;e++){
   int val=x+dpre[d]+epre[e]+both(3,4,d,e)+D(0,3,4,a,d,e)+D(1,3,4,b,d,e)+D(2,3,4,c,d,e);
   if(val>best){best=val;count=0;maxTypes.clear();}
   if(val==best){count++;maxTypes.insert({a,b,c,d,e});}
  }
 }
 printf("Exact two-level one-type test: %d rotation classes per top group; max %d (%llu maximizers).\n",N,best,count);
 assert(best==504);
 // A genuine clone has the old group's adjacencies to all other groups
 // and the selected leaf's adjacencies to the other four leaves there.
 set<array<int,5>> expected;
 for(int g=0;g<5;g++)for(int own=0;own<3;own++){
   array<int,5> res;
   for(int i=0;i<5;i++){
      array<int,5> v{};
      for(int j=0;j<5;j++){
         if(i!=g)v[j]=modarc(g,i)?1:modarc(i,g)?2:0;
         else v[j]=j==0?own:modarc(0,j)?1:modarc(j,0)?2:0;
      }
      auto q=v;
      for(int z=0;z<4;z++){rotate(q.begin(),q.begin()+1,q.end());v=min(v,q);}
      auto it=find_if(ts.begin(),ts.end(),[&](const T&t){return t.s==v;});
      assert(it!=ts.end()); res[i]=it-ts.begin();
   }
   expected.insert(res);
 }
 assert(expected==maxTypes);
 puts("All maximizing types are exactly the genuine leaf clones, up to within-fiber rotations.");

}
