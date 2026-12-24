// Integer-only certificate for the low-dimensional radial Renyi inequalities.
// c++ -std=c++17 -O3 check_blocks.cpp -o check_blocks && ./check_blocks
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;

using U = uint64_t;
using W = __uint128_t;
constexpr U B = U(1)<<60;
constexpr int precision = 25;
constexpr U Q = U(1)<<precision;
constexpr U firstStep=16;
constexpr int J = 300;

// Positive directed dyadics m*2^e, B <= m < 2B except for zero.
// up=false rounds to a lower bound, up=true to an upper bound.
template<bool up> struct D {
    U m; int e;
    D(U a=0):m(a),e(0) {
        assert(a<2*B);
        if(m) while (m<B) {m*=2; --e;}
    }
    template<bool side> explicit D(D<side> a):m(a.m),e(a.e){}
    static D norm(U m,int e){
        assert(B<=m && m<=4*B);
        D z;
        while(m>=2*B){ m=(m+up)/2; ++e; }
        z.m=m; z.e=e;
        return z;
    }
    friend D operator+(D a,D b) {
        if(!a.m) return b;
        if(!b.m) return a;
        if(a.e<b.e) swap(a,b);
        int s=a.e-b.e;
        U z=s>=61 ? U(up) : (b.m+(up?((U(1)<<s)-1):0))>>s;
        return norm(a.m+z,a.e);
    }
    friend D operator*(D a,D b) {
        if(!a.m||!b.m) return D(0);
        W z=W(a.m)*b.m;
        return norm(U((z+(up?B-1:0))>>60),a.e+b.e+60);
    }
    friend D operator/(D a,D b) {
        assert(b.m);
        if(!a.m) return D(0);
        W z=(W(a.m)<<61);
        return norm(U((z+(up?b.m-1:0))/b.m),a.e-b.e-61);
    }
};
using Lo=D<false>; using Hi=D<true>;
bool lessThan(Hi a, Lo b) {
    return b.m && (!a.m || a.e<b.e || (a.e==b.e && a.m<b.m));
}
template<class T> using Poly=vector<T>;
template<class T> Poly<T> mul(const Poly<T>& a,const Poly<T>& b) {
    Poly<T> c(a.size()+b.size()-1);
    for(size_t i=0;i<a.size();++i)
        for(size_t j=0;j<b.size();++j)
            c[i+j]=c[i+j]+a[i]*b[j];
    return c;
}
template<class T> Poly<T> power(const Poly<T>& a,int n) {
    if(n==0) return {T(1)};
    if(n==1) return a;
    auto h=power(a,n/2);
    auto q=mul(h,h);
    return n%2 ? mul(q,a) : q;
}
U choose(int a,int b){
    assert(0<=b && b<=a && a<=40);
    U z=1;
    for(int i=1;i<=b;++i) z=z*(a+1-i)/i;
    return z;
}
// Sum_{j>=0} t^j i!/(i+j)!, with t<=72. Tail after J is < term J.
template<bool up> D<up> series(int i, D<up> t){
    using T=D<up>;
    T s=1,u=1;
    for(int j=1;j<=J;++j){u=u*t/T(i+j); s=s+u;}
    return up?s+u:s;
}
// Coefficients in descending plateau powers, parameter p/Q.
// k=0 signals the logconcave test; num/den is 1 or 10/9 there.
template<bool up> Poly<D<up>> coeff(int d,int k,U p,int num=1,int den=1){
    using T=D<up>;
    T t=T(p)*T(num)/T(Q*den);
    D<!up> other=D<!up>(p)*D<!up>(num)/D<!up>(Q*den);
    T z=T(1)/T(series(0,other));
    Poly<T> v(d+1); v[0]=T(1);
    for(int i=1;i<=d;++i){
        T m;
        if(k==0) m=z*series(i,t);
        else {
            T b=1;
            for(int j=0;j<=k;++j) {m=m+T(choose(i+j-1,j))*b; b=b*z;}
            m=m/T(choose(i+k,k));
        }
        v[i]=T(choose(d,i))*m;
    }
    return v;
}
struct Values {Poly<Hi> L,R;};
struct Check {
    int d,k,K,N; long bins=0;
    Check(int a,int b):d(a),k(b),K(k?k:18),N(d+K+2){}
    Values at(U p){
        auto L=power(coeff<true>(d,k,p),N);
        auto B=power(coeff<true>(d+2,k,p),d);
        auto C=power(k?coeff<true>(d,k+2,p):coeff<true>(d,0,p,10,9),K);
        return {L,mul(B,C)};
    }
    void check(bool ok,int i,const char* region){
        if(!ok){cerr<<"FAIL "<<d<<" "<<k<<" "<<i<<" "<<region<<"\n"; exit(1);}
    }
    void first(const Values& end){
        auto a=coeff<true>(d,k,0);
        auto b=a; b[0]=Hi(0);
        for(int i=1;i<=d;++i)b[i]=a[i]*Hi((k?k:1)*i)/Hi(i+1);
        auto derivative=mul(power(a,N-1),b);
        auto initial=power(coeff<false>(d,k,0),N);
        for(int i=1;i<=d*N;++i)
            check(lessThan(end.R[i]+Hi(firstStep*N)*derivative[i]/Hi(Q),initial[i]),i,"first");
    }
    void tail(const Values& start){
        if(k){
            Poly<Lo> a(d+1);
            for(int i=0;i<=d;++i) a[i]=Lo(choose(d,i))/Lo(choose(i+k,k));
            auto lim=power(a,N);
            for(int i=1;i<=d*N;++i)check(lessThan(start.R[i],lim[i]),i,"tail-finite");
        } else {
            Poly<Hi> b(d+3),c(d+1);
            Hi f=1,g=1;
            for(int i=0;i<=d+2;++i){
                if(i){f=f*Hi(i);g=g*Hi(9)/Hi(10);}
                b[i]=Hi(choose(d+2,i))*f;
                if(i<=d)c[i]=Hi(choose(d,i))*f*g;
            }
            auto R=mul(power(b,d),power(c,K));
            auto left=power(coeff<false>(d,k,64*Q),N);
            Lo h=1;
            for(int i=1;i<=d*N;++i) {
                h=h*Lo(64);
                check(lessThan(R[i],left[i]*h),i,"tail-log");
            }
        }
    }
    void rec(U l,U r,const Values& a,const Values& b){
        check((l+r)%2==0,0,"dyadic depth");
        U m=(l+r)/2;
        auto L=power(coeff<false>(d,k,m),N);
        for(int i=1;i<=d*N;++i){
            Lo bound=L[i]*L[i];
            if(!lessThan(a.R[i]*b.L[i],bound)||!lessThan(b.R[i]*a.L[i],bound)){
                auto c=at(m);
                rec(l,m,a,c); rec(m,r,c,b);
                return;
            }
        }
        ++bins;
    }
    long run(){
        auto a=at(firstStep);
        first(a);
        for(U p=firstStep;p<64*Q;p*=2) {
            auto b=at(2*p);
            rec(p,2*p,a,b);
            a=b;
        }
        tail(a);
        return bins;
    }
};
int main(){
    long total=0;
    for(int d=2;d<=16;++d){
        long finite=0;
        for(int k=d;k<=17;++k) finite+=Check(d,k).run();
        long log_case=Check(d,0).run();
        cout<<d<<" "<<finite<<" "<<log_case<<endl;
        total+=finite+log_case;
    }
    cout<<"PASS "<<total<<endl;
}
