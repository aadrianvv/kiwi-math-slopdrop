#include <cstdio>
#include <vector>
#include <array>
#include <set>
#include <algorithm>
using namespace std;
int main(){
 vector<pair<int,int>> ps;
 for(int u=0;u<6;u++)for(int v=u+1;v<6;v++)ps.push_back({u,v});
 int pow3[16]={1};for(int i=1;i<=15;i++)pow3[i]=3*pow3[i-1];
 vector<array<int,6>> inds; vector<int> shadows;vector<array<int,4>> qs;
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)for(int c=b+1;c<6;c++)for(int d=c+1;d<6;d++){
   int m=(1<<a)|(1<<b)|(1<<c)|(1<<d);
   array<int,6> p;int t=0,s=0;
   for(int i=0;i<15;i++)if((m>>ps[i].first&1)&&(m>>ps[i].second&1)){p[t++]=i;s|=1<<i;}
   inds.push_back(p);shadows.push_back(s);qs.push_back({a,b,c,d});
 }
 bool ip4[729]={};
 for(int h=0;h<729;h++){
   int k=h,arc=0,t=0,out[4]={},in[4]={},A[4]={-1,-1,-1,-1};
   for(int u=0;u<4;u++)for(int v=u+1;v<4;v++){
     int b=k%3;k/=3;
     if(b){int s=b==1?u:v,e=b==1?v:u;out[s]++;in[e]++;A[s]=e;arc++;}
   }
   if(arc!=3)continue;
   for(int u=0;u<4;u++)if(in[u]==0){int v=u,seen=0;while(v>=0&&!(seen>>v&1)){seen|=1<<v;v=A[v];}if(seen==15)ip4[h]=true;}
 }
 bool seen[32768]={};
 int trits[15]={};
 for(int g=0;g<pow3[15];g++){
   int mask=0,shadow=0;
   for(int j=0;j<15;j++){
     int h=0;for(int e=0;e<6;e++)h+=trits[inds[j][e]]*pow3[e];
     if(ip4[h]){mask|=1<<j;shadow|=shadows[j];}
   }
   if(shadow==32767)seen[mask]=true;
   for(int i=0;i<15;i++){if(++trits[i]<3)break;trits[i]=0;}
 }
 set<int> maximal;
 for(int m=0;m<32768;m++)if(seen[m]){
   bool maxm=true;
   for(int u=m+1;u<32768;u++)if((u&m)==m&&seen[u]){maxm=false;break;}
   if(maxm)maximal.insert(m);
 }
 printf("Full-shadow labeled masks: %ld; maximal labeled masks: %ld\n",long(count(seen,seen+32768,true)),long(maximal.size()));
 set<int> canon;
 for(int m:maximal){
   array<int,6> perm={0,1,2,3,4,5};
   int lo=32767;
   do {
     int im=0;
     for(int j=0;j<15;j++)if(m>>j&1){
       auto q=qs[j];for(int&t:q)t=perm[t];sort(q.begin(),q.end());
       im|=1<<int(find(qs.begin(),qs.end(),q)-qs.begin());
     }
     lo=min(lo,im);
   }while(next_permutation(perm.begin(),perm.end()));
   canon.insert(lo);
 }
 for(int m:canon){
   printf("maximal up to labels: ");
   for(int j=0;j<15;j++)if(m>>j&1)for(int e=0;e<4;e++)printf("%d%s",qs[j][e],e==3?" ":"");
   printf("\n");
 }
}
