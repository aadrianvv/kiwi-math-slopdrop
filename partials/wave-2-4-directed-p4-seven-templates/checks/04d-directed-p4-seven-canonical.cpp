#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(){
 vector<int> quads;int qi[128];fill(qi,qi+128,-1);
 for(int a=0;a<7;a++)for(int b=a+1;b<7;b++)for(int c=b+1;c<7;c++)for(int d=c+1;d<7;d++){
   int m=(1<<a)|(1<<b)|(1<<c)|(1<<d);qi[m]=quads.size();quads.push_back(m);
 }
 array<int,7> p={0,1,2,3,4,5,6};vector<array<U,35>> pbit;
 do{array<U,35> b;for(int j=0;j<35;j++){
       int z=0,m=quads[j];for(int i=0;i<7;i++)if(m>>i&1)z|=1<<p[i];
       b[j]=U(1)<<qi[z];
   }pbit.push_back(b);
 }while(next_permutation(p.begin(),p.end()));
 vector<U> accepted;unordered_set<U> dominated;
 U m;ifstream f("04b-directed-p4-seven-masks.txt");
 while(f>>m){
   if(dominated.count(m))continue;
   U key=m;unordered_set<U> orb;
   for(auto const&b:pbit){U im=0;for(U s=m;s;s&=s-1)im|=b[__builtin_ctzll(s)];key=min(key,im);orb.insert(im);}
   accepted.push_back(key);
   // All relabelled submasks of this mask are dominated. To avoid huge memory,
   // record same-order orbits and test smaller masks against an orbit list.
   for(auto im:orb)dominated.insert(im);
 }
 vector<U> full;
 for(U mask:accepted){
   bool ismax=true;
   for(U big:full){
     if(__builtin_popcountll(big)<=__builtin_popcountll(mask))continue;
     for(auto const&b:pbit){
       U im=0;for(U s=mask;s;s&=s-1)im|=b[__builtin_ctzll(s)];
       if((im&big)==im){ismax=false;break;}
     }
     if(!ismax)break;
   }
   if(ismax)full.push_back(mask);
 }
 printf("Exact full-shadow classes: %zu; maximal up to relabeling: %zu\n",accepted.size(),full.size());
 for(U m:full){printf("%llu %d ",(unsigned long long)m,__builtin_popcountll(m));
    for(int j=0;j<35;j++)if(m>>j&1){for(int i=0;i<7;i++)if(quads[j]>>i&1)printf("%d",i);printf(" ");}printf("\n");}
}
