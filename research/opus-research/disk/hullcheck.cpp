// Exact layered enumeration (modulo the 8 symmetries of Z^2) of all minimal zero-sum words over
// the nonzero lattice points of norm^2 <= R.  Layer n+1 = all minimal words obtained from layer n by
// splitting one letter z into a+b (a,b in the disk).  Completeness: every minimal word of length >= 3
// over the disk has two letters at angle >= 120 degrees, whose sum lies in the disk (see STATUS/PROOF).
// Compact records: up to SMAX (index,multiplicity) pairs.
#include <bits/stdc++.h>
using namespace std;
const int SMAX=14; typedef array<uint16_t,SMAX> Rec; // entry = idx<<8 | mult, sorted descending, zero padded
int R,m,K; vector<pair<int,int>> P; map<pair<int,int>,int> id; int perm[8][512];
Rec canon(const vector<int>&w){ Rec best{};bool first=true; vector<uint16_t> t;
 for(int g=0;g<8;g++){t.clear();for(int i=0;i<K;i++)if(w[i]){if(w[i]>255){fprintf(stderr,"mult overflow\n");exit(2);}t.push_back((perm[g][i]<<8)|w[i]);}
  if((int)t.size()>SMAX){fprintf(stderr,"support overflow\n");exit(2);}
  sort(t.rbegin(),t.rend()); Rec r{}; for(size_t j=0;j<t.size();j++)r[j]=t[j]; if(first||r>best){best=r;first=false;}}
 return best;}

// ---- checks: (i) n <= max primitive circuit on own support (counted by support size);
//              (ii) n <= max primitive circuit over lattice points of conv(support)  [hull conjecture H]
typedef pair<int,int> pt;
long long cdet(pt a,pt b){return (long long)a.first*b.second-(long long)a.second*b.first;}
long long circmax(const vector<pt>&Q){ long long best=0; int k=Q.size();
 for(int i=0;i<k;i++)for(int j=0;j<k;j++){long long d=cdet(Q[i],Q[j]);
   if(d==0&&i<j&&(long long)Q[i].first*Q[j].first+(long long)Q[i].second*Q[j].second<0){ // opposite collinear
     long long g1=__gcd(abs(Q[i].first),abs(Q[i].second)),g2=__gcd(abs(Q[j].first),abs(Q[j].second));best=max(best,(g1+g2)/__gcd(g1,g2));}
   if(d>0)for(int l=0;l<k;l++){long long e=cdet(Q[j],Q[l]),f=cdet(Q[l],Q[i]);if(e>0&&f>0){long long s=d+e+f;if(s>best){long long g=__gcd(d,__gcd(e,f));best=max(best,s/g);}}}}
 return best;}
map<vector<int>,long long> hcache; map<int,long> ownviol,ownseen; long hviol=0,hseen=0;
void check(const vector<int>&w,int n){ vector<pt> q; for(int i=0;i<K;i++)if(w[i])q.push_back(P[i]); int s=q.size();
 ownseen[s]++; if(circmax(q)<n){ownviol[s]++;}
 vector<pt> h(2*s+2); sort(q.begin(),q.end()); int k=0;
 auto cr=[](pt o,pt a,pt b){return (long long)(a.first-o.first)*(b.second-o.second)-(long long)(a.second-o.second)*(b.first-o.first);};
 for(int i=0;i<s;i++){while(k>=2&&cr(h[k-2],h[k-1],q[i])<=0)k--;h[k++]=q[i];}
 for(int i=s-2,t=k+1;i>=0;i--){while(k>=t&&cr(h[k-2],h[k-1],q[i])<=0)k--;h[k++]=q[i];}
 h.resize(k-1); vector<int> key; for(auto&p:h)key.push_back(id[p]); sort(key.begin(),key.end());
 long long c; auto it=hcache.find(key);
 if(it!=hcache.end())c=it->second; else { vector<pt> in; int hn=h.size();
   for(auto&p:P){bool ok=true; if(hn>=3){for(int i=0;i<hn;i++)if(cr(h[i],h[(i+1)%hn],p)<0){ok=false;break;}}
     else ok=(cr(h[0],h[1],p)==0&&min(h[0],h[1])<=p&&p<=max(h[0],h[1])); if(ok)in.push_back(p);}
   c=circmax(in); hcache[key]=c; }
 hseen++; if(c<n){hviol++; if(hviol<=20){printf("H-VIOLATION n=%d hullmax=%lld:",n,c);for(int i=0;i<K;i++)if(w[i])printf(" (%d,%d)x%d",P[i].first,P[i].second,w[i]);puts("");}}
}
void dedupe(vector<Rec>&v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
int main(int c,char**v){R=atoi(v[1]); long D3=c>2?atol(v[2]):-1; m=(int)sqrt((double)R)+1;
 for(int x=-m;x<=m;x++)for(int y=-m;y<=m;y++)if((x||y)&&x*x+y*y<=R){id[{x,y}]=P.size();P.push_back({x,y});}
 K=P.size(); if(K>255){puts("K too big");return 1;}
 for(int g=0;g<8;g++)for(int i=0;i<K;i++){int x=P[i].first,y=P[i].second;if(g&1)x=-x;if(g&2)y=-y;if(g&4)swap(x,y);perm[g][i]=id[{x,y}];}
 vector<vector<pair<int,int>>> spl(K);
 for(int a=0;a<K;a++)for(int b=a;b<K;b++){auto it=id.find({P[a].first+P[b].first,P[a].second+P[b].second});if(it!=id.end())spl[it->second].push_back({a,b});}
 vector<Rec> cur; vector<int> w(K);
 for(int i=0;i<K;i++){fill(w.begin(),w.end(),0);w[i]=1;w[id[{-P[i].first,-P[i].second}]]=1;cur.push_back(canon(w));}
 dedupe(cur); vector<char>B; vector<int>L;
 for(int n=2;;n++){
  map<int,long> sup; for(auto&r:cur){int s=0;while(s<SMAX&&r[s])s++;sup[s]++;}
  printf("n=%d words=%zu supports:",n,cur.size());for(auto&p:sup)printf(" %d:%ld",p.first,p.second);puts("");
  if(cur.size()<=4)for(auto&r:cur){for(int j=0;j<SMAX&&r[j];j++)printf("(%d,%d)x%d ",P[r[j]>>8].first,P[r[j]>>8].second,r[j]&255);puts("");}
  for(auto&r:cur){fill(w.begin(),w.end(),0);for(int j=0;j<SMAX&&r[j];j++)w[r[j]>>8]=r[j]&255;check(w,n);}
  fflush(stdout);
  vector<Rec> nx;
  for(auto&r:cur){ fill(w.begin(),w.end(),0); for(int j=0;j<SMAX&&r[j];j++)w[r[j]>>8]=r[j]&255;
   int xl=0,xh=0,yl=0,yh=0;for(int i=0;i<K;i++){int a=P[i].first*w[i],b=P[i].second*w[i];if(a>0)xh+=a;else xl+=a;if(b>0)yh+=b;else yl+=b;}
   int wd=xh-xl+1+2*m,ht=yh-yl+1+2*m;
   for(int i=0;i<K;i++)if(w[i]&&spl[i].size()){
     // subset sums of w minus one copy of letter i
     B.assign((size_t)wd*ht,0);int o=(m-yl)*wd+(m-xl);L.assign(1,o);B[o]=1;
     for(int j=0;j<K;j++){int k=w[j]-(j==i);int st=P[j].second*wd+P[j].first;for(int q=0;q<k;q++){size_t z=L.size();for(size_t t=0;t<z;t++){int u=L[t]+st;if(!B[u]){B[u]=1;L.push_back(u);}}}}
     for(auto&ab:spl[i]){int a=ab.first,b=ab.second;int t1=o-P[a].second*wd-P[a].first,t2=o-P[b].second*wd-P[b].first;if(B[t1]||B[t2])continue;
       w[i]--;w[a]++;w[b]++; nx.push_back(canon(w)); w[i]++;w[a]--;w[b]--;}
     if(nx.size()>4000000)dedupe(nx);}
  }
  dedupe(nx);
  if(nx.empty()){printf("checked words=%ld, hull-conjecture violations=%ld, hulls=%zu\n",hseen,hviol,hcache.size());for(auto&p:ownseen)printf("support %d: words %ld, longer than every circuit on own support: %ld\n",p.first,p.second,ownviol[p.first]);printf("R=%d D=%d",R,n); if(D3>=0)printf(" D3=%ld %s",D3,n==D3?"EQUAL":"DIFFERENT"); puts("");return 0;}
  cur.swap(nx); vector<Rec>().swap(nx);
 }}
