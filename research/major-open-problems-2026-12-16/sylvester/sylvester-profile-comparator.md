# Tetrahedron comparison for all decreasing concave radial profiles

Research proof candidate, 17 December 2026. **Computer-assisted** (deterministic quadrature with error bounds and a finite inequality certificate). The geometric reduction is [sylvester-rectangular-shaking.md](sylvester-rectangular-shaking.md); [sylvester-profile-verifier.md](sylvester-profile-verifier.md) gives the arithmetic behind §§2 and 4 below. The one-variable curvature estimate in §3 uses the separate tail certificate. This does not claim the unrestricted three-dimensional Sylvester–Blaschke conjecture.

## 1. Statement and simplex tangent

Write $m(K)$ for the mean volume spanned by four iid uniform points divided by the volume of a three-dimensional convex body K. For $\Delta=\{x,y,t\ge0:x+y+t\le1\}$ write $m_*=m(\Delta)=13/720-\pi^2/15015$, the classical tetrahedron-picking value. The statement below covers every
\[
 K_L=\{x,y\ge0,\quad 0\le q=x+y\le r,\quad 0\le t\le L(q)\}
\]
with L continuous, nonincreasing, concave, nonnegative and not identically zero, $r>0$.

**Theorem.** $m(K_L)\le m_*$, strictly unless $L(q)=a(1-q/r)$ for some $a>0$. Consequently the upper comparison holds for every body with sections of the form $f(t)B$ (up to affine translation in t), B a planar convex body containing 0 and f concave and nonnegative. This latter implication uses only the geometric reduction cited above.

Use barycentric coordinates $(x,y,t,1-q-t)$, also outside the tetrahedron. For independent uniform barycentric rows $Y_i$ in the reference tetrahedron put
\[
 \psi(\lambda)=E|\det(\lambda,Y_1,Y_2,Y_3)|/m_*,\qquad
 \Gamma(q,v)=\int_0^1\psi(qu,q(1-u),(1-q)/2+v,(1-q)/2-v)\,du,
 \quad \gamma(q)=\Gamma(q,(1-q)/2).
\]
Here $\psi$ is defined on four-vectors, is positively homogeneous, convex and permutation-invariant. In particular $\Gamma$ is jointly convex, even in v and nondecreasing for $v\ge0$ at fixed q. Uniform X on any body K of volume $1/6$ in these coordinates satisfies
\[
                 m(K)/m_*\le(E\psi(X))^4.                              \tag{1}
\]
Indeed for a compactly supported probability law $\nu$ of barycentric rows, the expectation of the absolute determinant under $\nu^4$ is $4!$ times the volume of the zonoid $\int [0,\lambda]\,d\nu(\lambda)$, by the zonotope formula and approximation. Its fourth root is concave in the law by Brunn–Minkowski. Take the tangent along mixtures from the uniform law on $\Delta$ to the law of X and differentiate the fourfold polynomial. The ratio of the simplex volume to $1/6$ is exactly the absolute barycentric determinant. This argument allows the choice of affine coordinates of K to vary in the proof.

Rescaling the two horizontal coordinates together and the last separately, we may always impose $|K_L|=\int q L(q)dq=1/6$. With $u=q/r$ the profile takes the form
\[
 L(ru)=r^{-2}\int F_s(u)\,d\mu(s),\qquad
 F_s(u)=\frac{\min(1-s,1-u)}{1-s^3},\quad F_1(u)=1/3,                     \tag{2}
\]
where $\mu$ is a probability measure on $[0,1]$. Indeed for the concave function $r^2L(ru)$ integrate its nonpositive nonincreasing slope: it is its terminal value plus the initial negative slope magnitude times $1-u$ plus an integral of $\min(1-s,1-u)$ against its negative second derivative measure on $(0,1)$. Endpoint continuity and Tonelli justify infinite total curvature; $6\int_0^1u\min(1-s,1-u)\,du=1-s^3$. For the uniform law on this body,
\[
            2E q=r(1+\bar h),\qquad
 h(s)=s^3/(1+s+s^2),\quad\bar h=\int h\,d\mu .
\]
Thus if we impose the extra normalization $E q=1/2$, the support parameter is $r=1/(1+\bar h)\in[3/4,1]$. Section 3 uses this normalization for $r\ge .948$; §4 handles $\bar h\ge1/.948-1$ using a different affine chart. Equality then requires $r=1$, that is $\mu=\delta_0$.

## 2. Numerical inputs and their meaning

The deterministic companion verifier provides:

* $M=\psi(0,0,1,-1)<3.45$. This bounds $|\Gamma(q,v)-\Gamma(q,v')|/|v-v'|$ and also bounds every slope of $\gamma$ in absolute value, by writing its direction as an average of edge differences.
* Lower and upper bounds on $\gamma(k/16)$ for $k=0,\ldots,16$, used by the tail certificate.
* A nonnegative array $B_{ij}<6$ for $0\le i\le48,\ 0\le j\le72$, nondecreasing in j for each i, satisfying $B_{ij}\ge\Gamma(i/48,j/48)$. Write $B(q,v)$ for its bilinear interpolation at $0\le q\le1,\ 0\le v\le1.5$. By convexity in each argument, $B(q,|v|)\ge\Gamma(q,v)$ throughout this rectangle. No statistical sampling is used.

For scale, the non-rectangular kernel is evaluated by integrating three sorted cofactor ratios; the fourth cofactor is the normalization. The verifier derives the density, positive cubature and error bounds, not just approximate values.

## 3. Analytic comparison at the tetrahedral end

Normalize $E q=1/2$ and $r\ge.948$. Extend L by zero outside $[0,r]$ for integration. Write
\[
 \delta=L-(1-q)\quad(0\le q\le1),\qquad
 H=-6\int_0^1q^3\delta(q)\,dq,\qquad U=3\int_0^1q\delta(q)^2\,dq .
\]
In particular $\int q\delta=\int q^2\delta=0$. The tail estimate [sylvester-radial-tail-peano.md](sylvester-radial-tail-peano.md) gives
\[
                 6\int_0^1 q\delta(q)\gamma(q)dq\le-2.3 H.               \tag{3}
\]
Comparing the height integrals for $K_L$ and $\Delta$ about $t=1-q$ gives $E_{K_L}\psi-1\le-2.3H+M U$: the absolute remainder in the height integral is at most $M\delta(q)^2/2$ at each q, for either sign of $\delta$.

Here is the bound on U needed for strict comparison. The affine profile on $[0,r]$ with the two prescribed moments is
\[
 L_0(q)=(3r-2)/r^3+(3-4r)q/r^4
\]
extended by zero. Its quantities are $H_0=3(1-r)^2/10$ and $U_0=(1-r)^3(r+3)/(4r^4)$. On $[0,r]$,
\[
 L(ru)-L_0(ru)=r^{-2}\int D_s(u)\,d\mu(s),\quad
 D_s(u)=\frac{s^3((3-2s)-(4-3s)u)-(s-u)_+}{1-s^3},
 \qquad D_1=0.
\]
Indeed this subtracts the orthogonal projection of $F_s$ on affine functions for weight $u\,du$; both $D_0,D_1$ vanish. Orthogonality to $L_0-(1-q)$ on the common support and direct integrations give
\[
 H=H_0+\int H_s\,d\mu,\qquad U=U_0+3\int_0^r q(L-L_0)^2\,dq,
\]
\[
 H_s=-6r^2\int_0^1u^3D_s(u)\,du
     =\tfrac3{10}r^2h(s)(1-s),\qquad
 3r^{-2}\int_0^1uD_s(u)^2\,du=H_s R(s),
 \quad R(s)=\frac5{6r^4}\frac{s(1+3s)}{1+s+s^2}.
\]
Thus $H>0$ unless $r=1$. The triangle inequality in weighted $L^2$ followed by Cauchy–Schwarz gives
\[
 U-U_0\le \left(\int\sqrt{H_s R(s)}\,d\mu\right)^2
 \le (H-H_0)\int R(s)\,d\mu .
\]
R is increasing and concave as a function of h: $d(R'/h')/ds=-5(s^2+s+1)(2s^2+9s+3)/(3r^4s^3(s^2+2s+3)^2)$ for $s>0$. Since $\bar h\le1/.948-1<h(.45)$, Jensen gives $\int R\,d\mu\le R(.45)$. Both $3.45R(.45)$ and $3.45\cdot 5(1-r)(r+3)/(6r^4)$ are less than $2.3$ for this r range, as is checked at $r=.948$. This proves the claimed strict inequality via (1) and (3) unless $r=1$.

## 4. The remaining profiles: discretization, shear and two-point reduction

Now $\bar h\ge1/.948-1$. We will bound (1) strictly using the majorant B from §2. There are three reductions before a finite check.

### 4.1 Rounding the profile by a graded grid

Set $N=128$, $s_i=1-(1-i/N)^2$ for $0\le i\le N$. Approximate every $F_s$ by a probability mixture of the neighboring $F_a,F_b$ on this grid, using the chord of the **unnormalized** caps $G_s=(1-s^3)F_s$. For $a<s<b$ the linear interpolation of $G_a,G_b$ at s is pointwise at most $G_s$ since these are concave in s. Its mass loss under $6u\,du$, relative to the original mass, is
\[
 \varepsilon_s=\frac{(s-a)(b-s)(a+b+s)}{(1-s)(1+s+s^2)}
 \le\frac{4}{3N^2}=:\varepsilon .
\]
Indeed $\max_{s\in[a,b]}(s-a)(b-s)/(1-s)=(\sqrt{1-a}-\sqrt{1-b})^2$ (use the supremum for $b=1$), and $a+b+s\le1+2s\le(4/3)(1+s+s^2)$. Normalize the chord to mass one, so even for $b=1$ the result is a grid mixture. Leave grid points, including $s=1$, unchanged. The two normalized probability densities with respect to $6u\,du$ have total variation distance at most $\varepsilon_s$, since the original density is a mixture with weight $1-\varepsilon_s$ on the new one. Integrating gives a grid measure $\nu$ for which the horizontal laws have total variation distance at most $\varepsilon$; $|\bar h_\nu-\bar h_\mu|\le 2\varepsilon$ by the mean formula on the unit support. In particular
\[
                        .054<\bar h_\nu\le1/3 .
\]

### 4.2 A finite list of charts

Cover the latter range by the intervals $[k/1000,(k+17)/1000]$ for $k=54,71,\ldots,326$. For **any** interval containing $\bar h_\nu$, let
\[
 e=(2k+17)/2000,\quad Q=(1+.7e)^{-1},\qquad
 A(u)=\frac{(1-2e)+(3e-1)u}{2Q^2}.
\]
Rescale the horizontal support to Q, preserving volume, and write $q=Qu$. The two profiles in (2), original or rounded, now have height $L(q)=Q^{-2}\int F_s(u)\,d\mu(s)$ or the analogous expression for $\nu$. Apply the same volume-preserving affine height shear and translation $t\mapsto t+(1-q)/2-A(u)$ to both; thus their v intervals in §1 run from $-A$ to $L-A$. The choice of A centres the affine two-moment profile with parameter e. It need not centre every fibre. The entire evaluation stays in the rectangle for B: $Q>.81$, $0\le A\le1/(2Q^2)$, $0\le L\le1/Q^2$, and $L-A\le (1-\min(e,1-2e)/2)(1+.7e)^2<1.5$ on this e range (split at $1/3$).

The total variation distance between the two **body** laws in these coordinates is at most $\varepsilon$, as the intervals of any fixed q have the same lower endpoint and the conditional horizontal direction is uniform. Thus the original $E\psi$ is at most the rounded body's expectation of $B(q,|v|)$ plus $6\varepsilon$. The error is not doubled: $0\le B\le 6$.

### 4.3 A convex upper bound and the finite support reduction

For each q put
\[
 I_q(z)=\int_0^z B(q,\max(v,0))\,dv,\quad -1.5\le z\le1.5 .
\]
This is convex by monotonicity in the last variable; it is **linear** for negative z. For $L\ge0$,
\[
           \int_{-A}^{L-A}B(q,|v|)\,dv\le I_q(A)+I_q(L-A).              \tag{4}
\]
There is equality for $L\ge A$; otherwise the difference is $\int_0^{A-L}(B(q,v)-B(q,0))\,dv\ge0$. This particular extension avoids assuming convexity of the original shifted interval integral, which generally fails below its midpoint.

Consequently
\[
     \mathcal U_k(\nu)=6\int_0^Q q\,[I_q(A)+I_q(L-A)]\,dq
\]
is an upper bound and is convex in the finite vector $\nu$. At fixed k the admissible vectors form a simplex cut by a single moment interval. Its vertices are among all point masses with moment in that interval and all two-point laws whose mean h is an endpoint, by elementary perturbation on the support. Hence only these laws need checking. This is a convexity assertion about the **majorant**, not about the expected random volume itself.

### 4.4 Finite check

The arithmetic is specified in [sylvester-profile-verifier.md](sylvester-profile-verifier.md). Split each test profile's q range at both hinge locations, every $i/48$, and the midpoint of each resulting positive interval. On one such slab $[q_0,q_1]$ both arguments $A,L-A$ are affine, and $q\mapsto I_q(z)$ is affine at fixed z. Put $D(q,x)=I_q(A(x/Q))+I_q(L(x)-A(x/Q))$ with $A$ given above. First interpolate linearly in the second variable x between the two slab endpoints, an upper bound by convexity. Then interpolate in q, exactly at fixed x. Write
\[
 U=D(q_0,q_0),\quad V=D(q_1,q_1),\quad Z=D(q_0,q_1)+D(q_1,q_0).
\]
The upper bound on this slab's contribution to $\mathcal U_k$ is
\[
      \frac{q_1-q_0}{2}\big[q_0(3U+Z+V)+q_1(U+Z+3V)\big].
\]
The verifier sums this expression, computing the primitives from the grid by exact piecewise-quadratic formulas with bounded arithmetic error. Its 119416 tests (including repeated endpoint cases) have maximum below $.99911$. Since $.99911+6\varepsilon<1$, (1) proves strict comparison throughout the remaining range.

The tail proof uses only the one-dimensional boundary samples; the present middle-range proof uses only the two-dimensional upper grid. Neither replaces the conditional shaking comparison needed to reach all homothetic planar sections.
