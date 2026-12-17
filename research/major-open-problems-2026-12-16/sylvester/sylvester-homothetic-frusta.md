# All homothetic frusta satisfy the sharp 3D Sylvester–Blaschke bound

**Claim.** Let a full-dimensional convex body be the convex hull of two positively homothetic compact planar convex bodies in distinct parallel planes, allowing one of them to be a point, and allowing the homothety scale 1. No symmetry, polygonality, or smoothness of the planar bases is assumed. Its normalized ordinary tetrahedron mean is at most the tetrahedron value, with equality exactly for a tetrahedron.

This is an affine-profile corollary of the [fixed-profile Rogers–Shephard reduction](sylvester-homothetic-profile.md) together with the one-parameter certificate below. It does not cover nonhomothetic prismatoids, or general variable concave scalar profiles. The arbitrary-base fixed-profile comparison is structural; the remaining one-parametric check is finite deterministic arithmetic, not random sampling.

After an affine shear the nonzero scale profile is affine, so §1 of the cited reduction replaces the planar base by a triangle. A triangular frustum is then affinely equivalent to K_a={rY:a≤r≤1,Y∈F} where F is the face of the coordinate tetrahedron Δ opposite the origin, 0≤a<1. The prism is the affine-rescaled limit a→1. Write m=13/720−π²/15015 for the [Buchta–Reitzner normalized tetrahedron mean](https://arxiv.org/pdf/2412.07952#page=9) (the absolute determinant mean of four samples in this coordinate tetrahedron).

## Analytic end intervals

For $0<a\le .38$, let $F(x)$ be the one-point absolute-volume potential in the tetrahedron divided by its uniform average. At a vertex $v$, the three random rays have independent radii of density $3r^2$, so the normalized potential equals $A=(3/4)^3/(12m)=9/(256m)>101/50$ using the planar triangle mean $1/12$. At distance $r$ along a ray from $v$, the determinant identity after expressing the ray endpoint in signed barycentric coordinates on the three random projected points gives $F\ge A(1-4r/3)$: use $|1-z|\ge1-z$ and that an inverse radius averaged against the radius-tilted law has mean $4/3$. Thus the removed cap has average potential at least $A(1-a)>5/4$. For a probability law $\nu$, the fourth root of its tetrahedron mean is concave in the law, by Brunn–Minkowski for the lift zonoid of $(1,x)$. Its tangent at uniform $\Delta$ bounds the mean for $K_a$ by the original unnormalized mean times $(\int F\,d\nu)^4$. A cap of mass $a^3$ with average potential $>5/4$ makes $\int F\,d\nu<(1-a^3)^{1/4}$, since $1-(1-a^3)^{5/4}\le(5/4)a^3$. Dividing by the new body volume gives strictness.

For $.55\le a\le1$, put $A_j=1+a+\cdots+a^{j-1}$ and $P=1+4a+10a^2+4a^3+a^4$. The cone radius is independent of the planar point; its second moment is $(3/5)A_5/A_3$ and its variance is $(3/80)(1-a)^2P/A_3^2$, by integrating its density $3r^2/(1-a^3)$. Horizontal and vertical coordinates are uncorrelated after shearing the axis to the base centroid. Thus the isotropic constant satisfies $L_{K_a}^3=(3/(40\sqrt5))A_5\sqrt P/A_3^3$. At fixed covariance the ball maximizes the unnormalized first moment: its one-point potential, by affine Blaschke–Petkantschin, is proportional to the direction average of $g(\langle x,u\rangle)$, where $g(t)=\int_{-1}^1 |t-h|(1-h^2)^5dh$. Since $g$ is even and $g''$ decreases on the positive half-line, $g(\sqrt{\cdot})$ is concave. Normalize covariance to $I/5$ and write points in independent uniform radial form $R\rho(U)U$, where $\mathbb E\rho^2=1$ by the covariance trace. Jensen bounds the potential average by the ball average, and the same lift-zonoid tangent bounds the mean. Using the [ball mean $9/715$](https://arxiv.org/pdf/1601.07295), this yields $m(K_a)\le(9\pi/1430)A_5\sqrt P/A_3^3$. The ratio decreases: the derivative sign is that of $2A_5'P A_3+A_5 P' A_3-6A_5 P A_3'=-30a^2[(1-a^5)+2a(1-a^3)]$. The rational check at $a=.55$ below gives strictness through the prism limit.

## Exact middle-interval certificate

Let D_j(a) be the absolute determinant mean with j independent samples uniform on aΔ and the remaining 4−j on Δ. The deleted cap has normalized mass a³ in Δ. By expanding the four factors of the signed measure,
    m(K_a)=(m−4a³D₁(a)+6a⁶D₂(a)−4a⁹D₃(a)+a¹⁵m)/(1−a³)^5.
For j=1,2,3, dividing D_j by a^(j−1) makes it convex in a: subtract one of the scaled basepoints from the other columns and factor a out of the j−1 scaled differences, leaving an affine determinant inside the absolute value. This remains true for any fixed discrete sampling laws in place of the affected Δ samples.

For j=1 use three independent centroid-grid laws and one exact continuous Δ sample, giving a lower bound L₁ by convexity of the absolute determinant in each input. For j=2 use three independent vertex-grid laws and one exact continuous **unscaled** Δ sample, giving an upper bound U₂ for D₂/a. For j=3 use three independent centroid laws on the scaled inputs and one continuous unscaled Δ sample, giving a lower bound L₃ for D₃/a². These are convex functions of a for the same affine-determinant reason.

The symmetric grid is easiest in four nonnegative barycentric coordinates summing to 1. Cut at multiples of 1/n. Each full-dimensional cell has integer floors k_i with ∑k_i=n−r for r∈{1,2,3}. The residual nλ−k is the hypersimplex {0≤u_i≤1,∑u_i=r}. The r=1 and 3 cells are unit tetrahedra, the r=2 cell an octahedron of four times that volume (subtract the four excluded unit tetrahedra from the sum-two simplex of volume eight units). The centroid residual is (r/4,…,r/4). Convexity and a mean-preserving rounding to cell vertices give opposite Jensen bounds. For the vertex rounding, any barycentric representation in the cell can be symmetrized over coordinate permutations; the uniform cell law then assigns equal averaged mass to each vertex (the action on its vertices is transitive). Cell vertex masses are 1/4 for the tetrahedral types and 4/6 for the octahedral type, in unit cell-volume weights. The j=3 centroid approximation is instead the sorted-uniform grid: condition the three order statistics of iid uniform variables on the ordered bin indices, use the exact conditional means in each repeated bin, and weight by bin multinomial multiplicity. Their spacings generate a uniform Δ sample.

For the remaining exact sample, if the linear determinant has values v_i at the four vertices of Δ, the positive-part mean is one fourth the third divided difference of x_+⁴ at those values (the simplex form of the Hermite–Genocchi formula). When only one value a is positive, this is a⁴/[4∏_{j≠i}(a−v_j)] directly by the tetrahedral cap formula. With positive a,b and negative values −c,−d, cancellation of the divided difference gives positive-part mean
    [a²b²(a+b)+(c+d)ab(a²+ab+b²)+cd(a+b)(a²+b²)] /
        [4(a+c)(a+d)(b+c)(b+d)].
This is valid at ties by continuity. For three positives reverse the overall sign. In all cases E|linear determinant|=2E positive_part−(∑v_i)/4. All v_i in the replay below are scaled integers and these identities are evaluated by exact integer division, rounded outwards at scale 1024 before averaging.

Let t be in a grid interval [a_i,a_{i+1}]. Lower bound L₁,L₃ by extending the secant from the preceding grid interval, using the lower value at a_i and the upper at a_{i−1}; convexity gives this lower bound. Upper bound U₂ by interpolation of the two upper endpoint values. To prove strictness it suffices to check positivity after dividing the gap by t³:
    m_hi(−5+10t³−10t⁶+5t⁹−2t¹²)+4 L₁,low(t)−6t⁴ U₂,up(t)+4t⁸ L₃,low(t),
where m_hi≥m since the parenthesis is negative, using π>157/50. The resulting degree-12 polynomial has strictly positive Bernstein coefficients on each exact subinterval. This Bernstein computation uses rational arithmetic, and *all* the quadrature error has already been subtracted by rounding D₁,D₃ down, D₂ up, and using the indicated directed interval endpoints in the secants.

## Standalone executable replay

Compile with C++17 and GMP (e.g. `g++ -O3 -std=c++17 certificate.cpp -lgmpxx -lgmp`). This does not call any random generator or use floating point. The interval table is in units of 10⁻⁷. The determinant arguments in the inner sums are scaled by q d³ where q=100 and d is the integer grid coordinate denominator. Sample-probability weights are integers divided by W; the exact sample expectation is evaluated at scale 1024 and outward rounded before summing. The factor 2 (two identical discrete slots) or 6 (three) restores multiplicity of unordered pairs/triples; coincident discrete inputs in those same-scale slots have determinant zero. For the first two cases the symmetry of the other three coordinates under permutations of the unscaled triangle F reduces one outer loop; the collision and symmetry divisions are not approximations. All ordinary signed integers used for individual vertex determinants are below 2²⁸ in modulus (asserted); products and sums in the certificate use arbitrary-precision integers.

```cpp
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
#include <gmpxx.h>
using std::array; using std::vector;
using I=mpz_class;
using Z=mpz_class;
using R=mpq_class;
using J=std::int64_t;
constexpr J sc=1024, q=100, scale=10000000;
struct Pt { J x,y,z,w; };
struct Grid { vector<Pt> p; J d=0,W=0; };
struct Pair { J x,y,z,p,r,s,w; }; // difference and its cross with the first point
struct Int { I lo=0,hi=0; };
struct Rat { R lo,hi; };

Grid symgrid(int n,bool vertices) {
    std::map<array<J,3>,J> M;
    for(int r=1;r<=3;++r)
    for(int i=0;i<=n-r;++i)
    for(int j=0;j<=n-r-i;++j)
    for(int k=0;k<=n-r-i-j;++k) {
        if(!vertices) M[{4*i+r,4*j+r,4*k+r}]+=(r==2?4:1);
        else for(int m=1;m<15;++m) {
            int b0=m&1,b1=(m>>1)&1,b2=(m>>2)&1,b3=(m>>3)&1;
            if(b0+b1+b2+b3==r) M[{i+b0,j+b1,k+b2}]+=(r==2?8:3);
        }
    }
    Grid G; G.d=(vertices?1:4)*n;
    for(auto [x,m]:M){G.p.push_back({x[0],x[1],x[2],m}); G.W+=m;}
    assert(G.W==(vertices?12:1)*n*n*n);
    return G;
}

Grid sortedgrid(int n) {
    Grid G; G.d=12*n;
    for(J i=0;i<n;++i)for(J j=i;j<n;++j)for(J k=j;k<n;++k) {
        array<J,3> b={i,j,k},v{};
        J w=6;
        for(int s=0;s<3;) {
            int e=s+1;while(e<3&&b[e]==b[s])++e;
            const int m=e-s;
            if(m==2)w/=2;
            if(m==3)w/=6;
            for(int t=s;t<e;++t)v[t]=12*b[s]+12*(t-s+1)/(m+1);
            s=e;
        }
        G.p.push_back({v[0],v[1]-v[0],v[2]-v[1],w}); G.W+=w;
    }
    assert(G.W==n*n*n);
    return G;
}

Int expr(J a,J b,J c,J d) {
    array<J,4> v={a,b,c,d};
    int np=0,nn=0;
    J sum=0;
    for(J x:v){assert(-(1LL<<28)<x&&x<(1LL<<28)); np+=(x>0);nn+=(x<0);sum+=x;}
    if(!np || !nn){I h=I(sc/4)*(sum>=0?sum:-sum);return {h,h};}
    if(np>nn){for(J &x:v)x=-x;sum=-sum;np=nn;}
    I N,D;
    if(np==1) {
        J a=*std::max_element(v.begin(),v.end());
        N=I(a)*a*a*a; D=1;
        for(J x:v)if(x<=0)D*=a-x;
    }else{
        assert(np==2);
        array<I,2> pos={},neg={};int p=0,n=0;
        for(J x:v)if(x>0)pos[p++]=x;else neg[n++]=-x;
        I a=pos[0],b=pos[1],c=neg[0],d=neg[1],aa=a*a,bb=b*b,ab=a*b;
        N=aa*bb*(a+b)+(c+d)*ab*(aa+ab+bb)+c*d*(aa+bb)*(a+b);
        D=(a+c)*(a+d)*(b+c)*(b+d);
    }
    N*=sc; D*=2;
    I z=N/D-I(sc/4)*sum;
    assert(z>=0);
    return {z,z+(N%D!=0?1:0)};
}

Rat test(int n,J t,int which) {
    Grid G=which==3?sortedgrid(n):symgrid(n,which==2);
    const auto &P=G.p;
    J d=G.d,W=G.W;
    Int total;
    auto add=[&](J w,J a,J b,J c,J e) {
        Int z=expr(a,b,c,e);total.lo+=w*z.lo;total.hi+=w*z.hi;
    };
    if(which!=3) {
        vector<Pair> F;
        for(std::size_t i=0;i<P.size();++i)for(std::size_t j=i+1;j<P.size();++j) {
            auto u=P[i],v=P[j];const J X=v.x-u.x,Y=v.y-u.y,Z=v.z-u.z;
            F.push_back({X,Y,Z,Y*u.z-Z*u.y,Z*u.x-X*u.z,X*u.y-Y*u.x,u.w*v.w});
        }
        for(auto k:P) if(k.x<=k.y&&k.y<=k.z) {
            const J U=k.x,V=k.y,S=k.z;
            const J ww=k.w*(U==S?1:(U==V||V==S?3:6));
            for(auto f:F) {
                const auto [A,B,C,p,r,s,w]=f;
                const J X=q*p-t*(B*S-C*V);
                const J Y=q*r-t*(C*U-A*S);
                const J Z0=q*s-t*(A*V-B*U);
                if(which==1) {
                    const J O=-t*(U*p+V*r+S*s);
                    add(w*ww,O,O+d*X,O+d*Y,O+d*Z0);
                }else{
                    // Instead use cross(f.diff,k), with the scaled pair held fixed.
                    const J X2=q*(B*S-C*V)-t*p, Y2=q*(C*U-A*S)-t*r, Z2=q*(A*V-B*U)-t*s;
                    const J O=t*(U*p+V*r+S*s);
                    add(w*ww,O,O+d*X2,O+d*Y2,O+d*Z2);
                }
            }
        }
    }else{
        for(std::size_t i=0;i<P.size();++i)
        for(std::size_t j=i+1;j<P.size();++j)
        for(std::size_t k=j+1;k<P.size();++k) {
            auto a=P[i],b=P[j],c=P[k];
            const J X=b.x-a.x,Y=b.y-a.y,Z=b.z-a.z,U=c.x-a.x,V=c.y-a.y,S=c.z-a.z;
            const J p=Y*S-Z*V,r=Z*U-X*S,s=X*V-Y*U;
            const J O=-t*(a.x*p+a.y*r+a.z*s);
            add(a.w*b.w*c.w,O,O+q*d*p,O+q*d*r,O+q*d*s);
        }
    }
    I den=I(q)*d*d*d*W*W*W*sc, mult=which==3?6:2;
    return {R(Z(mult*total.lo))/R(Z(den)),R(Z(mult*total.hi))/R(Z(den))};
}

J bin(int n,int k) {
    J a=1; for(int i=1;i<=k;++i)a=a*(n-i+1)/i; return a;
}
void cover(const array<J,7>& p,const array<J,7>& u,const array<J,7>& v) {
    const J h=v[0]-u[0],d=u[0]-p[0];
    const R a=R(u[0])/100,b=R(h)/100;
    const R mh=R(13)/720-R(157*157)/(50*50*15015);
    array<R,13> P{};
    auto add=[&](R c,int j,int shift) {
        R A=1;
        for(int i=0;i<j;++i)A*=a;
        for(int i=0;i<=j;++i){
            P[i+shift]+=c*R(bin(j,i))*A;
            A=A/a*b;
        }
    };
    add(-5*mh,0,0);add(10*mh,3,0);add(-10*mh,6,0);add(5*mh,9,0);add(-2*mh,12,0);
    add(R(4*u[1])/scale,0,0);add(R(4*(u[1]-p[2])*h)/(scale*d),0,1);
    add(R(-6*u[4])/scale,4,0);add(R(-6*(v[4]-u[4]))/scale,4,1);
    add(R(4*u[5])/scale,8,0);add(R(4*(u[5]-p[6])*h)/(scale*d),8,1);
    for(int i=0;i<=12;++i) {
        R c=0;for(int j=0;j<=i;++j)c+=P[j]*bin(i,j)/bin(12,j);
        assert(c>R(1)/1000);
    }
}

int main() {
    const vector<array<J,7>> table={
      {36,233791,233794,301135,301138,253795,253798},
      {38,228633,228636,294007,294010,248480,248483},
      {41,221140,221143,283537,283540,240663,240666},
      {44,213959,213962,273357,273360,233049,233052},
      {47,207110,207113,263493,263496,225661,225664},
      {50,200610,200613,253970,253973,218521,218524},
      {53,194487,194490,244852,244855,211653,211656},
      {55,190623,190626,238997,239000,207237,207240},
      {57,186943,186946,233337,233340,202960,202963},
    };
    for(auto x:table) {
        array<int,3> n={9,10,7};
        for(int j=1;j<=3;++j){
            auto v=test(n[j-1],x[0],j);
            assert(v.lo>=R(x[2*j-1])/scale && v.hi<=R(x[2*j])/scale);
        }
    }
    for(std::size_t i=1;i+2<table.size();++i)cover(table[i-1],table[i],table[i+1]);
    const R a=R(11)/20;
    const R b=1+a+a*a,c=b+a*a*a+a*a*a*a;
    const R P=1+4*a+10*a*a+4*a*a*a+a*a*a*a;
    const R mlo=R(13)/720-R(22*22)/(7*7*15015);
    const R A=R(9*22)/(1430*7);
    assert(A*A*c*c*P<mlo*mlo*b*b*b*b*b*b);
    std::cout<<"homothetic frusta: certificate passed\n";
}
```

The table was independently generated by the same centroid/vertex and one-continuous-point formulas, with margins exceeding the 1/1024 per summand rounding envelope in the integer replay, and the Bernstein conversion was replayed with exact BigInt rationals: six interval minima respectively exceed .00782, .00605, .00449, .00311, .00189, .00124. The standalone C++ replay independently passed all interval and endpoint checks. The two guard rows at .36 and .57 are harmless; the last is not needed for the left-secant lower bounds.

Every positive-depth triangular frustum is strictly below the tetrahedron, including the prism limit. Arbitrary homothetic bases with both nonzero slices therefore have strict inequality from the fixed-profile lift. The remaining case a=0 is a pyramid; the monotone polygonal reduction plus the strict R206 near-simplex neighborhood gives strictness unless its planar base is already a triangle (see [§4 of the fixed-profile reduction](sylvester-homothetic-profile.md)). Thus equality is exactly the actual tetrahedra. Targeted literature checks found individual prism/tetrahedral volume evaluations and the general shadow movement theorem, not this entire homothetic-frustum comparison. Priority remains provisional and this is not the original unrestricted conjecture.
