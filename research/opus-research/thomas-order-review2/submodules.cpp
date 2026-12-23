// Exact count of the Aut(Q;<)_(C)-submodules of F_p[[Q]^k] (finitely supported functions on increasing k-tuples), C a set of
// 0 or 1 named points.  By duality: closed G_(C)-invariant subgroups of (C_p)^{[Q]^k}.
// g++ -O2 -o submodules submodules.cpp ;  ./submodules p k n t spare named [samples]
// Every submodule is a sum of cyclic ones <v>.  <v> (v a function on the k-subsets of n points) is represented by its trace
// on t inner points of Q: span of ALL order-embedded copies of v in a window with `spare` extra points in every gap of the
// inner points, intersected with the functions supported on inner points.  A window can only make traces too small;
// so the numbers are upper-bound artefacts until they stop changing with `spare`.  named=1: the first of the n points may
// be placed on the named point (middle inner point); all ways of placing/omitting the named point are generated.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <set>
#include <algorithm>
#include <functional>
#include <random>
using namespace std; typedef vector<unsigned char> V; typedef vector<V> Mat;
int p,inv_[64];
static bool addrow(vector<V>&B,V v){int N=v.size();for(int i=0;i<N;i++)if(v[i]){if(B[i].empty()){int c=inv_[v[i]];for(int j=i;j<N;j++)v[j]=v[j]*c%p;B[i]=v;return true;}int c=p-v[i];const V&b=B[i];for(int j=i;j<N;j++)v[j]=(v[j]+c*b[j])%p;}return false;}
static Mat rref(const Mat&R,int N){vector<V>B(N);for(auto&r:R)addrow(B,r);for(int i=N-1;i>=0;i--)if(!B[i].empty())for(int j=i+1;j<N;j++)if(B[i][j]&&!B[j].empty()){int c=p-B[i][j];for(int l=j;l<N;l++)B[i][l]=(B[i][l]+c*B[j][l])%p;}Mat o;for(auto&b:B)if(!b.empty())o.push_back(b);return o;}
int main(int c,char**a){p=atoi(a[1]);int k=atoi(a[2]),n=atoi(a[3]),t=atoi(a[4]),sp=atoi(a[5]),nm=atoi(a[6]);long smp=c>7?atol(a[7]):0;
 for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)inv_[i]=j;
 int w=t+sp*(t+1);vector<int>inn(w,0);vector<int>ip;for(int i=0;i<t;i++){ip.push_back(sp+i*(sp+1));inn[ip[i]]=1;}int star=nm?ip[t/2]:-1;
 auto combs=[&](int w,int k){vector<vector<int>>r;vector<int>s(k);function<void(int,int)>f=[&](int i,int b){if(i==k){r.push_back(s);return;}for(int x=b;x<w;x++){s[i]=x;f(i+1,x+1);}};f(0,0);return r;};
 auto W=combs(w,k);stable_sort(W.begin(),W.end(),[&](const vector<int>&x,const vector<int>&y){auto q=[&](const vector<int>&z){for(int u:z)if(!inn[u])return 0;return 1;};return q(x)<q(y);});
 map<vector<int>,int>id;for(size_t i=0;i<W.size();i++)id[W[i]]=i;int N=W.size(),nin=combs(t,k).size(),off=N-nin;
 auto base=combs(n,k);auto E=combs(w,n);int m=base.size();
 // position of the named point relative to the n points: pos=2i+1 on point i, pos=2i in gap i
 vector<vector<vector<int>>> G(nm?2*n+1:1);
 for(auto&e:E){int q=0;if(nm){while(q<n&&e[q]<star)q++;bool on=q<n&&e[q]==star;q=on?2*q+1:2*q;}vector<int>r(m);for(int i=0;i<m;i++){vector<int>s;for(int x:base[i])s.push_back(e[x]);r[i]=id[s];}G[q].push_back(r);}
 map<Mat,Mat>cyc; /* trace -> basis in the whole window: traces are not additive, so sums are formed in the window */long tot=1;for(int i=0;i<m;i++){tot*=p;if(tot>100000000)break;}mt19937 rng(1);
 auto doit=[&](const V&v){for(auto&g:G){if(g.empty())continue;vector<V>B(N);for(auto&r:g){V x(N,0);for(int i=0;i<m;i++)x[r[i]]=v[i];addrow(B,x);}Mat tr;for(int i=off;i<N;i++)if(!B[i].empty())tr.push_back(V(B[i].begin()+off,B[i].end()));Mat key=rref(tr,nin);if(!cyc.count(key)){Mat f;for(auto&b:B)if(!b.empty())f.push_back(b);cyc[key]=f;}}};
 if(!smp)for(long s=1;s<tot;s++){V v(m);long y=s;int lead=0;for(int i=0;i<m;i++){v[i]=y%p;y/=p;if(!lead)lead=v[i];}if(lead==1)doit(v);}
 else for(long s=0;s<smp;s++){V v(m,0);for(auto&x:v)x=rng()%3?0:rng()%p;bool z=true;for(auto x:v)if(x)z=false;if(!z)doit(v);}
 auto tr=[&](const vector<V>&B){Mat r;for(int i=off;i<N;i++)if(!B[i].empty())r.push_back(V(B[i].begin()+off,B[i].end()));return rref(r,nin);};
 map<Mat,Mat>all;all[Mat()]=Mat();vector<Mat>fr;for(auto&x:cyc){all[x.first]=x.second;fr.push_back(x.first);}
 while(!fr.empty()){Mat x=all[fr.back()];fr.pop_back();for(auto&y:cyc){vector<V>B(N);for(auto&r:x)addrow(B,r);for(auto&r:y.second)addrow(B,r);Mat z=tr(B);if(!all.count(z)){Mat f;for(auto&b:B)if(!b.empty())f.push_back(b);all[z]=f;fr.push_back(z);}}if(all.size()>300){puts("too many");return 1;}}
 printf("p=%d k=%d gens on %d pts, trace on %d, spare %d, named %d%s: cyclic %zu submodules %zu dims",p,k,n,t,sp,nm,smp?" (random)":"",cyc.size(),all.size());map<int,int>d;for(auto&x:all)d[x.first.size()]++;for(auto&x:d)printf(" %d^%d",x.first,x.second);puts("");}
