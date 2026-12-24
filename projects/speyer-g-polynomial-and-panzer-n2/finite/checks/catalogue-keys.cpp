// Isomorphism-class keys for a catalogue file (verification campaign, 2026-12).
// Same key() as the zipped enumerate_speyer_small_binary_catalogue.cpp; main() prints one normalized
// key per input line, so two catalogue files can be compared as sets of classes: sort -u and comm.
// Usage: catalogue-keys N R FILE ; build like the enumerator (nauty header and nauty.a).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
#include <cstdlib>
extern "C" {
#include "nauty.h"
}

using Mat=std::vector<int>;
using Mask=uint32_t;
static int pc(Mask x) { return __builtin_popcount(x); }

static std::vector<Mask> kernel(const Mat& a, int r) {
    const int n=a.size();
    std::vector<Mask> row(r,0);
    for(int j=0;j<n;j++)
        for(int i=0;i<r;i++)
            if((a[j]>>i)&1) row[i]|=1u<<j;
    int k=0; std::vector<int> piv;
    Mask pm=0;
    for(int j=0;j<n && k<r;j++) {
        int i=k; while(i<r && !(row[i]&(1u<<j))) ++i;
        if(i==r) continue;
        std::swap(row[k],row[i]);
        for(int l=0;l<r;l++) if(l!=k && row[l]&(1u<<j)) row[l]^=row[k];
        piv.push_back(j); pm|=1u<<j; ++k;
    }
    assert(k==r);
    std::vector<Mask> out;
    for(int j=0;j<n;j++) if(!(pm&(1u<<j))) {
        Mask u=1u<<j;
        for(int i=0;i<r;i++) if(row[i]&(1u<<j)) u|=1u<<piv[i];
        out.push_back(u);
    }
    return out;
}

static Mat dual(const Mat& m,int r) {
    auto h=kernel(m,r);
    Mat out(m.size());
    for (size_t j=0;j<m.size();j++)
        for(size_t i=0;i<h.size();i++)
            if(h[i]&(1u<<j)) out[j]|=1u<<i;
    return out;
}

static std::string key(const Mat& a,int r) {
    auto bs=kernel(a,r);
    std::vector<Mask> words{0};
    for(Mask u:bs) {
        size_t k=words.size();
        for(size_t i=0;i<k;i++) words.push_back(words[i]^u);
    }
    const int n=a.size();
    std::vector<std::vector<Mask>> by(n+1);
    for(size_t j=1;j<words.size();j++) by[pc(words[j])].push_back(words[j]);
    std::vector<Mask> cir;
    std::vector<int> ends;
    for(int l=1;l<=n;l++) {
        size_t k=cir.size();
        for(Mask u:by[l]) {
            bool minimal=true;
            for(size_t j=0;j<k;j++)
                if((cir[j]&u)==cir[j]) {minimal=false;break;}
            if(minimal) cir.push_back(u);
        }
        if(cir.size()!=k) ends.push_back(n+cir.size()-1);
    }
    using Finger=std::array<uint16_t,16>;
    std::vector<Finger> f(n);
    for(Mask C:cir){
        const int l=pc(C);
        for(Mask z=C;z;z&=z-1)++f[__builtin_ctz(z)][l];
    }
    const int nv=n+cir.size();
    std::vector<int> lab(nv),ptn(nv,1);
    for(int i=0;i<nv;i++)lab[i]=i;
    std::sort(lab.begin(),lab.begin()+n,[&](int i,int j){return f[i]<f[j];});
    bool tied=false;
    for(int i=0;i<n-1;i++){
        ptn[i]=f[lab[i]]==f[lab[i+1]];
        tied|=ptn[i];
    }
    ptn[n-1]=0;
    for(int i:ends)ptn[i]=0;
    if(tied){
        const int m=SETWORDSNEEDED(nv);
        std::vector<graph> g(nv*m),cg(nv*m);
        std::vector<int> orb(nv);
        EMPTYGRAPH(g.data(),m,nv);
        for(size_t j=0;j<cir.size();j++) for(Mask x=cir[j];x;x&=(x-1))
            ADDONEEDGE(g.data(),__builtin_ctz(x),n+j,m);
        DEFAULTOPTIONS_GRAPH(options);
        options.getcanon=TRUE;
        options.defaultptn=FALSE;
        statsblk stats;
        densenauty(g.data(),lab.data(),ptn.data(),orb.data(),&options,&stats,m,nv,cg.data());
        assert(stats.errstatus==0);
    }
    // The canonical graph orders its first n vertices (ground elements).
    // Normalize coordinates using the greedy basis in that order. This short
    // key is exact: an equal normalized ordered representation implies an
    // isomorphism, and binary representations with the same circuits agree
    // when normalized on the same ordered basis.
    std::array<int,128> coords; coords.fill(-1); coords[0]=0;
    std::vector<int> span{0};
    int basis=0;
    for(int j=0;j<n;j++){
        int x=a[lab[j]];
        if(coords[x]>=0)continue;
        const int q=1<<basis++;
        size_t k=span.size();
        for(size_t h=0;h<k;h++){
            int y=span[h];coords[y^x]=coords[y]^q;span.push_back(y^x);
        }
    }
    assert(basis==r);
    std::string result;
    result.reserve(n);
    for(int i=0;i<n;i++)result.push_back(char(coords[a[lab[i]]]));
    return result;
}

static Mat wheel(int r) {
    Mat a;
    for(int i=0;i<r;i++) a.push_back(1<<i);
    for(int i=0;i<r;i++) a.push_back((1<<i)|(1<<((i+1)%r)));
    return a;
}
static void add(Mat a,int r,std::vector<Mat>& bucket,std::unordered_set<std::string>& seen) {
    auto hash=key(a,r);
    if(seen.insert(hash).second) {
        Mat normalized;normalized.reserve(hash.size());
        for(unsigned char u:hash)normalized.push_back(int(u));
        bucket.push_back(std::move(normalized));
    }
}
static std::vector<Mat> next(const std::vector<Mat>& same_rank,const std::vector<Mat>& lower_rank,int n,int r) {
    std::vector<Mat> bucket;
    std::unordered_set<std::string> seen;
    auto extend=[&](Mat a,int k,bool both) {
        std::vector<bool> used(1<<k,false);
        assert(k<=12);
        for(int v:a) {assert(v);used[v]=true;}
        a.push_back(0);
        for(int u=1;u<(1<<k);u++) if(!used[u]) {
            a.back()=u;
            if(both) add(dual(a,k),r,bucket,seen);
            else add(a,r,bucket,seen);
        }
    };
    if(n==2*r) add(wheel(r),r,bucket,seen);
    for(const Mat& a:same_rank) extend(a,r,false);
    for(const Mat& a:lower_rank) extend(dual(a,r-1),n-r,true);
    return bucket;
}

static std::vector<Mat> read_mat(const std::string& p,int n) {
    std::ifstream in(p);assert(in.good());std::vector<Mat> A;
    Mat v(n);
    while(in>>v[0]){
        for(int j=1;j<n;j++){bool ok=bool(in>>v[j]);assert(ok);}
        A.push_back(v);
    }
    return A;
}
int main(int argc,char**argv){
    int n=std::atoi(argv[1]),r=std::atoi(argv[2]);
    auto A=read_mat(argv[3],n);
    for(const Mat& a:A){auto h=key(a,r);for(int i=0;i<n;i++)std::cout<<(i?" ":"")<<int((unsigned char)h[i]);std::cout<<"\n";}
}
