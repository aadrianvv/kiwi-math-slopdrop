# Spherical Delaunay degrees: relative transfer of rare Poisson sidedness probabilities

Research proof, 19 December 2026.

Akopyan, Edelsbrunner and Nikitenko, [The Beauty of Random Polytopes Inscribed in the 2-Sphere (2020), §9, question 7](https://arxiv.org/pdf/2007.07783#page=17), ask whether the planar sidedness asymptotics apply to vertices of the uniform spherical random hull. We give relative transfer, including growing rare degrees, without requiring any new planar sidedness asymptotic. The target is the marginal degree of a uniformly labelled vertex, and thus also the expectation of the number of degree-$k$ vertices. It is not a joint count theorem.

**Theorem.** Fix $d\ge2$ and let $q_{n,k}$ denote the probability that a prescribed vertex of the convex hull of $n$ iid uniform points on $S^d$ has degree $k$. Let $p_{d,k}$ denote the probability that the Palm cell of a unit-intensity Poisson–Voronoi tessellation of $\mathbb R^d$ has $k$ facets. Then for every integer sequence $d+1\le k=o(n^{2/(d+2)})$,
\[
 \frac{q_{n,k}}{p_{d,k}}\longrightarrow1 .
\]
In the same range, the rescaled spherical cell in the tangent chart, with its active neighbours, conditional on degree $k$, differs in total variation by $o(1)$ from the planar (more generally $\mathbb R^d$) Palm model conditional on $k$ facets. The exceptional event that the spherical cell does not lie in the open chart hemisphere has vanishing conditional probability. In $d=2$ the range is $k=o(\sqrt n)$; any valid planar sidedness equivalent then transfers relatively to this range.

[Calka (2003)](https://doi.org/10.1239/aap/1067436323) computed planar sidedness probabilities by integral expressions; [Hilhorst (2005)](https://arxiv.org/abs/cond-mat/0507567) analyzed their large-$k$ equivalent. These are comparison inputs one may use, not new planar claims; our proof does not depend on Hilhorst's asymptotic analysis. The exact conditional Gamma scaling below is the elementary one-cell instance of the Poisson complementary-theorem mechanism. Fixed-window Poisson convergence alone does not give the asserted relative errors for small probabilities.

## 1. Exact tangent chart and the two integrals

By rotation fix the prescribed vertex at $p$ equal to the north pole. All the sampled points are vertices almost surely. Cutting its tangent cone by a hyperplane transverse to $p$, its incident edge rays correspond precisely to the vertices of the convex hull of the stereographic points corresponding to the other samples. Equivalently, on the northern chart $u=(x,1)/\sqrt{1+|x|^2}$, a sample of polar angle $\theta$ and tangent angular direction $\xi$ gives the cell constraint
\[
  u\cdot p\ge u\cdot q
  \quad\Longleftrightarrow\quad
  x\cdot \xi\le \tan(\theta/2)
  \quad\Longleftrightarrow\quad
  x\cdot Y\le |Y|^2/2,\qquad Y=2\tan(\theta/2)\xi .
\]
Thus for bounded chart cells the degree is the number of active Euclidean Voronoi halfspaces. The chart cell is bounded exactly if the vectors $Y$ are not all in a closed hemisphere of directions, up to null degeneracies. In that case the spherical cell lies entirely in the open northern hemisphere: for every nonzero horizontal direction there is a constraint with strictly positive left tangent product, which rules out an equatorial or southern direction. The angular directions are iid uniform, so by Wendel's formula the exception has probability
\[
   2^{1-m}\sum_{j=0}^{d-1}\binom{m-1}{j},\qquad m=n-1 .
\]
Use the scale $y=(m/\omega_d)^{1/d}Y$, and scale $x$ identically, where $\omega_d=|S^d|$. The resulting sample density is
\[
 f_m(y)=m^{-1}g_m(y),\qquad g_m(y)=\left(1+c_d|y|^2/m^{2/d}\right)^{-d},
 \qquad c_d=\omega_d^{2/d}/4 .                                      \tag{1}
\]
Indeed stereographic mapping with $Y/2=\tan(\theta/2)\xi$ gives surface density $\omega_d^{-1}(1+|Y|^2/4)^{-d}$ in $Y$-coordinates.

For an ordered tuple $\mathbf y=(y_1,\dots,y_k)$ let $C(\mathbf y)$ be the polytope from those Euclidean halfspaces. Let $\mathcal G_k$ be the set where it is bounded with all $k$ halfspaces active as facets. Its flower
\[
   F=\bigcup_{z\in C(\mathbf y)} B(z,|z|)
\]
is the set of locations that would change the cell (open balls suffice and the boundary is measure zero). Write $A=|F|$, and $R=\max_{z\in C(\mathbf y)}|z|$. Then $F$ contains a radius-$R$ ball tangent to the origin and is contained in the centered radius-$2R$ ball. All $y_i$ have length $\le2R$, by existence of a contact point on their facets. Consequently $R^d\asymp_d A$ on $\mathcal G_k$. Mecke's formula and the binomial counterpart give, respectively,
\[
 p_{d,k}=\frac1{k!}\int_{\mathcal G_k}e^{-A}\,d\mathbf y,\qquad
 q^\mathrm{chart}_{n,k}=\binom m k
     \int_{\mathcal G_k}\left(\prod_i f_m(y_i)\right)
           \big(1-\mu_m(F)\big)^{m-k}\,d\mathbf y, \quad \mu_m(F)=\int_F f_m . \tag{2}
\]
The absence test is exact: any additional point in the open flower strictly cuts $C$, and none outside cuts it. Conversely the actual active neighbours give the unique contributing unordered tuple (and each of its $k!$ orders under Mecke). Boundaries of any candidate flower are null because for a polytope finite vertex balls give the same flower, as the inequality $|y|^2<2y\cdot z$ is linear in $z$.

In the probability law on tuples defined by the Poisson integral in (2), normalized by $p_{d,k}$, the conditional law of $A$ is $\Gamma(k,1)$, regardless of $d$. In polar coordinates in $\mathbb R^{dk}$ the good domain is conical and $A(r\mathbf u)=r^d A(\mathbf u)$. Substituting $A$ for $r$ in $r^{dk-1}dr$ gives the factor $A^{k-1}dA$ times a shape-only factor; the Poisson weight adds $e^{-A}$. Thus $A$ is also independent of the normalized tuple shape.

## 2. Relative control, including tails

The likelihood ratio of the two unnormalized integrands in (2) is
\[
  L_m(\mathbf y)=\frac{(m)_k}{m^k}\prod_i g_m(y_i)
                (1-\mu_m(F))^{m-k} e^{A}.
\]
Uniformly for $A\le\delta m$ with $\delta>0$ sufficiently small, (1) and $R^d\asymp A$ give
\[
 \left|m\mu_m(F)-A\right|\le C_d A^{1+2/d}m^{-2/d},\qquad
 \left|\sum_i\log g_m(y_i)\right|\le C_d k (A/m)^{2/d}.
\]
Since $\mu_m(F)\le A/m$, the log-binomial expansion and the falling factorial give the additional errors $O(k A/m+A^2/m+k^2/m)$ in $\log L_m$. In particular, if $A\le M_m k$, choose $M_m\to\infty$ slowly enough that all errors tend uniformly to zero. Such a choice is possible because $k=o(m^{2/(d+2)})$ gives both $k^2/m=o(1)$ and $k^{1+2/d}/m^{2/d}=o(1)$ when $d\ge2$.

For $M_m k<A\le\delta m$, the factor $g_m$ is bounded below on $F$ by a positive dimension-dependent constant, so $\mu_m(F)\ge c A/m$. Since $k=o(m)$, the binomial weight is at most $e^{-c' A}$; all other ratio factors except $e^A$ are at most one. Under the Poisson conditional law this tail is bounded by
\[
  (c')^{-k}\,\mathbb P\{\Gamma(k,1)>c' M_m k\}=o(1),
\]
uniformly even if $k$ stays bounded, by the exponential moment at $1/2$. The Poisson tail itself is equally negligible.

For $A>\delta m$, the flower contains a ball tangent to the origin of radius at least $c''m^{1/d}$. Its $\mu_m$-mass has uniformly positive lower bound: dilation by $m^{-1/d}$ gives a fixed positive density, and each such tangent ball contains a fixed-size tangent ball in its center direction. Thus the tail of the entire binomial integral is at most $\binom m k e^{-c'''(m-k)}$, since $\prod f_m$ integrates to one. To compare it to $p_{d,k}$, the simple lower bound
\[
    p_{d,k}\ \ge\ \exp[-C_d k\log(k+1)]                             \tag{3}
\]
suffices. For completeness, choose $k$ directions on $S^{d-1}$ with separation $\ge c_d k^{-1/(d-1)}$ including the coordinate antipodes for $k\ge2d$; a greedy packing with a sufficiently small constant supplies these, and the coordinate directions force a bounded limiting cell. Place one point within a radius $c'_d k^{-2/(d-1)}$ about each such unit vector, and no other Poisson points in a fixed ball around the origin. Each chosen halfspace stays uniquely active at its own midpoint (all other scalar inequalities have strict slack from squared angular separation); the coordinate anchor constraints uniformly bound the cell and thus the flower inside the fixed ball. This event has probability at least (3). For the finitely many $d+1\le k<2d$, use well separated directions containing a regular simplex and adjust the constants. Since $k\log m=o(m)$ in the asserted range, both the far tail and the Wendel exception are negligible relatively to (3).

These estimates give $\mathbb E_{\rm Pois}|L_m-1|=o(1)$, including the full tails under the conditional law defined by (2). They prove relative transfer and total-variation convergence of the normalized conditional ordered tuple laws (assign either model a uniform ordering of its active points). The Voronoi cell is a measurable function of this tuple. Stirling-scale asymptotics of $p_{d,k}$ itself and the endpoint $k\asymp n^{2/(d+2)}$ are outside the claim.