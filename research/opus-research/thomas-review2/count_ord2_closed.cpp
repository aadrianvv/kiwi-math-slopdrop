// EXACT traces: closed Aut(Q,<)-invariant subgroups E of F_2^{[Q]^2}.  y canonical over s points = F_2-function on pairs of positions
// (2s+1 positions, odd = point used at most once).  E(y)_W := restriction of the closed span of G.y to W points = span of all pull-backs
// of y along weakly increasing maps [W]->positions that hit each point at most once; no boundary effect.
// s<=2 exhaustively, s=3,4,5 random (dense, and sparse with <=3 nonzero values).  Then closure under sums.
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u; typedef vector<u> B;
static bool ins(B&b,u v){for(u r:b)if(v>>(63-__builtin_clzll(r))&1)v^=r; if(!v)return false; int t=63-__builtin_clzll(v); for(u&r:b)if(r>>t&1)r^=v; b.insert(upper_bound(b.begin(),b.end(),v,greater<u>()),v);return true;}
int main(int c,char**a){int W=atoi(a[1]); int S=atoi(a[2]), R=atoi(a[3]); mt19937_64 rnd(7); set<B> cyc,all; all.insert(B());
 for(int s=0;s<=S;s++){int P=2*s+1; map<pair<int,int>,int> id; for(int j=0;j<P;j++)for(int i=0;i<=j;i++)if(!(i==j&&i%2)){int z=id.size();id[{i,j}]=z;} int d=id.size();
  vector<vector<int>> pl; vector<int> e(W); function<void(int,int)> rec=[&](int k,int st){if(k==W){vector<int> w;for(int j=0;j<W;j++)for(int i=0;i<j;i++)w.push_back(id[{e[i],e[j]}]);pl.push_back(w);return;} for(int x=st;x<P;x++){if(k&&x==e[k-1]&&x%2)continue;e[k]=x;rec(k+1,x);}}; rec(0,0); shuffle(pl.begin(),pl.end(),rnd);
  auto doit=[&](u y){B b;for(auto&w:pl){u v=0;for(size_t k=0;k<w.size();k++)v|=(y>>w[k]&1)<<k;ins(b,v);if((int)b.size()==W*(W-1)/2)break;}return b;}; size_t before=cyc.size();
  if(s<=2)for(u y=1;y<(1ull<<d);y++)cyc.insert(doit(y)); else for(int t=0;t<R;t++){u y; if(t%2)y=rnd()&((1ull<<d)-1); else{y=0;int z=1+rnd()%3;while(z--)y^=1ull<<(rnd()%d);} cyc.insert(doit(y));}
  if(cyc.size()!=before||s==0){all.clear();all.insert(B());vector<B> fr(1);while(fr.size()){vector<B>nf;for(auto&x:fr)for(auto&g:cyc){B y=x;for(u r:g)ins(y,r);if(all.insert(y).second)nf.push_back(y);}fr=nf;}}
  printf("W=%d, canonical over <=%d points (%s): %zu cyclic, %zu closed subgroups\n",W,s,s<=2?"all":"sample",cyc.size(),all.size());fflush(stdout);}
}
