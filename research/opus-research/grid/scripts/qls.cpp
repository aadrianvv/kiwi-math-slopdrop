// local search for property Q: H:G x G->[R], G=F_2^m; bad square: rows b,b^d identical on cols t,t^d
#include <bits/stdc++.h>
using namespace std;
int m,R,N; vector<int> H;
inline int h(int b,int t){return H[b*N+t];}
inline bool bad(int b,int t,int d){int b2=b^d,t2=t^d;return h(b,t)==h(b2,t)&&h(b,t2)==h(b2,t2);}
int main(int argc,char**argv){
  m=atoi(argv[1]);R=atoi(argv[2]);long long iters=atoll(argv[3]);unsigned seed=argc>4?atoi(argv[4]):1;
  N=1<<m; mt19937 rng(seed); H.assign(N*N,0); for(auto&x:H)x=rng()%R;
  long long cost=0; for(int d=1;d<N;d++)for(int b=0;b<N;b++)if(b<(b^d))for(int t=0;t<N;t++)if(t<(t^d))cost+=bad(b,t,d);
  fprintf(stderr,"init cost %lld\n",cost);
  double T=argc>6?atof(argv[6]):0.3; long long best=cost;
  for(long long it=0;it<iters&&cost>0;it++){
    int b=rng()%N,t=rng()%N,old=h(b,t),nw=rng()%(R-1); if(nw>=old)nw++;
    int before=0,after=0;
    for(int d=1;d<N;d++)before+=bad(b,t,d);
    H[b*N+t]=nw;
    for(int d=1;d<N;d++)after+=bad(b,t,d);
    int dc=after-before;
    if(dc<=0|| (double)(rng()%1000000)/1e6<exp(-dc/T)) cost+=dc; else H[b*N+t]=old;
    if(cost<best){best=cost;}
    if(it%2000000==0)fprintf(stderr,"it %lld cost %lld best %lld\n",it,cost,best);
  }
  printf("m=%d R=%d final cost %lld\n",m,R,cost);
  if(cost==0){FILE*f=fopen(argv[5]?argv[5]:"H.txt","w");for(int b=0;b<N;b++){for(int t=0;t<N;t++)fprintf(f,"%d",h(b,t));fprintf(f,"\n");}fclose(f);}
}
