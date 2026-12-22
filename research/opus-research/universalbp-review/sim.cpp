// Non-vacuous large test of Property P after one and after two applications of Lemma 3.2.
// Hosts are generated independently of the walk (as the proof requires a walk for each host) and are streamed.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef vector<int> V;
mt19937_64 rg(2024); int ri(int a,int b){return a+(int)(rg()%(b-a+1));}
struct Step{int l,d,A,K; double h; int m; int L; double Lam,h2;};
V step(const V&u,Step&s){ s.L=s.K*(s.l+s.d)+s.d; double e=1.0/s.A; s.Lam=(1+e)*(s.A+1)/2+2; s.h2=s.m*s.Lam*s.h; V w;
  do{ w.assign(1,0); int cur=0; ll sum=0;
    for(int i=0;i<s.m;i++){int b=s.d+ri(0,s.K-1)*(s.l+s.d),a=ri(1,s.A); sum+=a;
      while(cur!=b){cur+=cur<b?1:-1; if(cur!=b)w.push_back(cur);} for(int c=0;c<a;c++)for(int x:u)w.push_back(x+b); cur=b+1;}
    while(cur!=1){cur--; w.push_back(cur);} 
  }while((double)w.size()>s.h2);
  for(size_t i=1;i<w.size();i++) if(abs(w[i]-w[i-1])!=1){puts("NOT A WALK");exit(1);}
  if(w[0]!=0||w.back()!=1||*max_element(w.begin(),w.end())>=s.L||*min_element(w.begin(),w.end())<0){puts("BAD RANGE");exit(1);} return w;}
double kap(double k,const Step&s){double e=1.0/s.A; return k*(1-2*e)/((1+e)*(1+(double)s.d/s.l)*(1+6*e+e*e));}
// host families over rows [0,R)
struct Host{int kind,R,l,d,K; mt19937_64 g; deque<int> q; ll c=0; const V*in; 
  Host(int k,int R,Step s,ll seed,const V*in):kind(k),R(R),l(s.l),d(s.d),K(s.K),g(seed),in(in){}
  int r(int a,int b){return a+(int)(g()%(b-a+1));}
  int next(){ if(q.empty())fill(); int x=q.front(); q.pop_front(); return x;}
  void fill(){ c++;
    if(kind==0) for(int i=0;i<R;i++)q.push_back(i);                      // ascending staircase H_{n,n}
    else if(kind==1) for(int i=R-1;i>=0;i--)q.push_back(i);              // descending
    else if(kind==2) for(int i=0;i<R;i++)q.push_back(r(0,R-1));          // iid
    else { int w=l+d; int b= kind==3? (int)(c%(R/w))*w : kind==4? (R/w-1-(int)(c%(R/w)))*w : r(0,max(0,R-w));  // bursts over windows
      int len= kind==5? r(1,40):20;
      if(kind>=6){ int span=kind==7?R-4:l; int lo=r(0,R-span); int reps=kind==7?1:r(1,3); for(int z=0;z<reps;z++)for(int x:*in) q.push_back(lo+x); } // tight copies of an INDEPENDENT inner walk
      else for(int i=0;i<len;i++)for(int x=0;x<w&&b+x<R;x++)q.push_back(b+(i&1?w-1-x:x)); } } };
int main(int ac,char**av){ int two=atoi(av[1]); ll N=atoll(av[2]); int A=atoi(av[3]);
  V u={}; Step s1; s1.l=2;s1.d=1;s1.A=A;s1.K=A; s1.h=2*((s1.K*3+1+1)/2); for(int i=0;i<s1.h/2;i++){u.push_back(0);u.push_back(1);} double k=0.5;
  auto setm=[&](Step&s,double kk){double e=1.0/s.A; s.m=(int)ceil(2/(e*e)*log(1+2.0*N/(s.d*kk*s.l)))+1;};
  setm(s1,k); V ind=u; V w=step(u,s1); double k1=kap(k,s1); Step last=s1; V inner=u;
  if(two){ V other=step(u,s1); Step s2; s2.l=s1.L;s2.d=max(1,s1.L/A);s2.A=A;s2.K=A;s2.h=s1.h2; setm(s2,k1); if(s2.K*(s2.l+s2.d)+s2.d>s2.h){puts("(i) fails");return 1;}
    inner=w; w=step(inner,s2); k1=kap(k1,s2); last=s2; ind=other; }
  double need=k1*last.h2*last.L; printf("scales=%d N=%lld A=%d m=%d l'=%d |u'|=%zu h'=%.0f kappa'=%.5f bound kappa'h'l'=%.4g\n",two+1,N,A,last.m,last.L,w.size(),last.h2,k1,need); bool ok=true;
  for(int kind=0;kind<8;kind++){ int R=last.L+4; double mn=1e300; int fin=0,inf=0; 
    vector<signed char> H; if(N<=450000000){Host h(kind,R,last,77+kind,kind==7?&w:&ind); H.resize(N); for(auto&x:H)x=h.next();} else {puts("N too large");return 1;}
    for(int tr=0;tr<(two?12:200);tr++){ int s=ri(-1,R-last.L+1); ll t=tr%4==0?0:(ll)(rg()%(N/2)); ll c=0; size_t i=0; ll x=t;
      for(;x<N&&i<w.size();x++){int z=H[x]-s; if(z>=0&&z<last.L)c++; if(z==w[i])i++;}
      if(i<w.size())inf++; else{fin++; mn=min(mn,(double)c);} }
    printf("  host %d: finite %d infinite %d  min usage %.4g  usage/bound %.2f  usage/(h'l') %.3f\n",kind,fin,inf,fin?mn:0,fin?mn/need:0,fin?mn/(last.h2*last.L):0); if(fin&&mn<need){ if(kind<7)ok=false; else puts("     (host 7 is packed with the chosen walk itself: violation EXPECTED, negative control)"); } }
  puts(ok?"  BOUND HELD IN EVERY SAMPLE FOR HOSTS 0-6":"  VIOLATION"); }
