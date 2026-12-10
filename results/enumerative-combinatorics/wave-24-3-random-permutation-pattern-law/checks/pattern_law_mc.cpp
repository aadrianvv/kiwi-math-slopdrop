// SANITY-ONLY independent check for Wave 24.3 (verification campaign, 2026-12); the proof
// does not use it. See REPLAY.md for commands and expected output.
// The "prod over pairs" column is prod_{i<j} (1-2^{-(a+b)}) with a=j-i, b=|pi_i-pi_j|.
// mode "exact n": enumerate all permutations of [n]; X = number of distinct patterns
//   (all lengths, empty pattern included) ; prints sum X, sum X^2 (exact integers).
// mode "mc n S seed": Monte Carlo; also computes, per permutation, the fraction of subsets
//   with no descending swap (the proof's Section-1 proxy) and the limiting product formula.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int n;
struct Key{u64 a,b;bool operator<(const Key&o)const{return a!=o.a?a<o.a:b<o.b;} bool operator==(const Key&o)const{return a==o.a&&b==o.b;}};
static vector<Key> keys;
long long countPatterns(const vector<int>&p){
  u64 N=1ULL<<n; keys.resize(N);
  for(u64 m=0;m<N;m++){
    unsigned vm=0; for(int i=0;i<n;i++) if(m>>i&1) vm|=1u<<p[i];
    u64 a=0,b=0; int k=0;
    for(int i=0;i<n;i++) if(m>>i&1){ u64 r=__builtin_popcount(vm&((1u<<p[i])-1)); if(k<12) a|=r<<(5*k); else b|=r<<(5*(k-12)); k++; }
    b|=(u64)k<<58; keys[m]={a,b};
  }
  sort(keys.begin(),keys.end());
  return unique(keys.begin(),keys.end())-keys.begin();
}
long long noSwap(const vector<int>&p){
  vector<pair<unsigned,unsigned>> B; // (support mask without j, bit j)
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
    int lo=min(p[i],p[j]),hi=max(p[i],p[j]); unsigned s=0;
    for(int t=0;t<n;t++) if((t>=i&&t<=j)||(p[t]>=lo&&p[t]<=hi)) s|=1u<<t;
    B.push_back({s&~(1u<<j),1u<<j});
  }
  long long c=0; unsigned N=1u<<n;
  for(unsigned m=0;m<N;m++){ bool ok=true; for(auto&b:B) if((m&b.second)&&!(m&b.first)){ok=false;break;} c+=ok; }
  return c;
}
double limitProduct(const vector<int>&p){ // prod over all pairs (1-2^{-(a+b)})
  double r=1; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){int a=j-i,b=abs(p[i]-p[j]); r*=1-ldexp(1.0,-(a+b));} return r;
}
int main(int argc,char**argv){
  string mode=argv[1]; n=atoi(argv[2]);
  vector<int>p(n); iota(p.begin(),p.end(),0);
  if(mode=="exact"){
    __int128 s1=0,s2=0; long long cnt=0;
    do{ long long X=countPatterns(p); s1+=X; s2+=(__int128)X*X; cnt++; }while(next_permutation(p.begin(),p.end()));
    printf("n=%d perms=%lld sumX=%lld sumX2=%lld E[X]/2^n=%.6f Var/4^n=%.6f\n",n,cnt,(long long)s1,(long long)s2,
      (double)s1/cnt/pow(2,n),((double)s2/cnt-pow((double)s1/cnt,2))/pow(4,n));
  } else {
    int S=atoi(argv[3]); mt19937_64 g(atoi(argv[4]));
    double m1=0,m2=0,dsum=0,dmax=0,q1=0,q2=0,l1=0;
    for(int s=0;s<S;s++){ shuffle(p.begin(),p.end(),g);
      double x=countPatterns(p)/pow(2,n), y=noSwap(p)/pow(2,n), z=limitProduct(p);
      m1+=x;m2+=x*x;dsum+=y-x;dmax=max(dmax,y-x);q1+=y;q2+=y*y;l1+=z; }
    printf("n=%d S=%d E[X/2^n]=%.5f E[(X/2^n)^2]=%.5f Var=%.5f | E[noSwap]=%.5f Var=%.5f | mean gap noSwap-canon=%.5f max=%.5f | E[prod over pairs]=%.5f\n",
      n,S,m1/S,m2/S,m2/S-(m1/S)*(m1/S),q1/S,q2/S-(q1/S)*(q1/S),dsum/S,dmax,l1/S);
  }
}
