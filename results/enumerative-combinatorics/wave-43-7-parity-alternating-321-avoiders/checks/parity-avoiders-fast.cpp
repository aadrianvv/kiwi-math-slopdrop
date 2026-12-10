#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_map>
using namespace std;
using U=uint64_t;
using I=__uint128_t;
string decimal(I x){if(!x)return "0";string s;while(x){s.push_back('0'+x%10);x/=10;}reverse(s.begin(),s.end());return s;}
int main(int argc,char** argv){
 int n=argc>1?atoi(argv[1]):40,flip=argc>2?atoi(argv[2]):0;
 assert(n>=0 && n<=60 && (flip==0 || flip==1));
 auto key=[](U h,U a,U b){return ((a|(1ull<<h))<<32)|b;};
 unordered_map<U,I>D,Z;
 D[key(0,0,0)]=1;
 U visit=1,peak=1;
 for(int t=1;t<=n;++t){
   Z.clear();Z.reserve(D.size()*2);int p=t&1;
   for(auto [s,m]:D){
      U hi=s>>32, h=bit_width(hi)-1, A=hi^(1ull<<h),B=s&0xffffffffull;
      for(int a=0;a<2;++a)for(int b=0;b<2;++b){
         if(b&&(!h||((A&1)^p^flip)))continue;
         if(!a&&((h&&((B&1)^p^flip))||(!h&&(b||flip))))continue;
         int k=int(h)+a-b;
         if(k>n-t)continue;
         U AA=(A|(a?U(p)<<h:0))>>b;
         U BB=(B|(b?0:U(p)<<h))>>(1-a);
         auto fit=[&](U x){int reps=k-1-popcount((x^(x>>1))&((1ull<<(k-1))-1));return k+reps+int((x&1)^flip^(1-p))<=n-t;};
         if(k&&(!fit(AA)||!fit(BB)))continue;
         Z[key(k,AA,BB)]+=m;
      }
   }
   visit+=Z.size();peak=max(peak,U(Z.size()));swap(D,Z);
 }
 cout<<n<<" "<<decimal(D[key(0,0,0)])<<" "<<visit<<" visited, "<<peak<<" peak\n";
}
