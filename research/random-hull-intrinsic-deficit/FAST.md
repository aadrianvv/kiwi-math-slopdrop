# Sharp fast powers for all intermediate intrinsic volumes of random hulls

Research draft. The main result identifies the smallest possible deficit **at the level of the power of the sample size**. In particular it answers the lower side of the two unnumbered guesses immediately after (3.11) in [Bárány 1989, printed p.675](https://www.renyi.hu/~barany/cikkek/34.pdf#page=5), including the specifically mentioned surface-area case in three dimensions. The reference powers for smooth bodies and fixed polytopes are $2/(d+1)$ and $1/(d-j+1)$, respectively (see [Theorems 3–4, p.674](https://www.renyi.hu/~barany/cikkek/34.pdf#page=4)); the general gap is also discussed in [Bárány's 2008 survey, printed p.344, after (6.3)](https://www.renyi.hu/~barany/cikkek/113.pdf#page=6). For a different extension of the smooth asymptotic under a rolling-ball hypothesis see [Böröczky–Hoffmann–Hug, Theorem 1.1](https://www.renyi.hu/~carlos/quermass.pdf#page=3).

## 1. Result

Fix $d\ge3$, $1<j<d$. Put
$$
      f=j-1,\qquad k=d-j,\qquad \beta=\frac{2}{k+2},\qquad
      \gamma=1-\beta=\frac{k}{k+2}.
$$
Write $B$ for the Euclidean unit ball, $K_n$ for the hull of $n$ independent uniform points of a convex body $K$ or of a uniform Poisson sample there with expected size $n$, and $K[t]$ for the set of points in $K$ at which every closed cap containing the point has volume at least $t|K|$. For any fixed $0<p<\infty$ consider any of the relative deficits
$$
 D_j(K,n)=
 \frac{\|V_j(K)-V_j(K_n)\|_p}{V_j(K)}
  \qquad\text{or}\qquad
 D_j(K,n)=
 \frac{V_j(K)-V_j(K[1/n])}{V_j(K)} .
$$
Here $V_j$ is the $j$th intrinsic volume, the empty hull has zero intrinsic volumes, and the $p$-moment expression means the $p$th root of the absolute $p$th moment, also when $p<1$.

**Theorem.** Uniformly over $rB\subset K\subset RB$ for any prescribed $0<r<R<\infty$, for large $n$,
$$
                            D_j(K,n)\ge c_{d,p,r,R} n^{-\beta}.
 \tag{1}
$$
Conversely there is a **single fixed** convex body $B\subset K\subset 2B$ for the given $d,j$ such that simultaneously for all three models and every fixed finite positive $p$,
$$
      D_j(K,n)\le C_{d,p}\, n^{-\beta}
                     \exp\!\left(C_d\sqrt{\log n\,\log\log n}\right).
 \tag{2}
$$
Moreover examples satisfying (2) with body-dependent constants are dense among all convex bodies in Hausdorff distance. The floating bound also holds with threshold $2/n$.

Thus on the whole sequence $D_j(K,n)=n^{-2/(d-j+2)+o(1)}$ for the constructed body, and likewise for the infimum over bodies between the two indicated balls. For every individual fixed body a corresponding lower bound holds with body-dependent constants after translation. We do not prove a matching constant-factor estimate or a universal lower constant independent of eccentricity. The fixed fast example may depend on $j$.

Since
$$
       \frac2{d-j+2}>
                 \max\!\left(\frac2{d+1},\frac1{d-j+1}\right)
                           \qquad(1<j<d),
$$
even a lower bound at the faster of the two classical orders fails. In dimension three the fast power for surface area is $2/3$ rather than the proposed $1/2$.

The lower bound uses approximate monotonicity of optimizing pairs in projected slices. For the construction, we take a convergent sum of circumscribed bodies whose normal subdivisions are refined near **only the normal loci where the accumulated support face has reached dimension at least $f$**. The later summands preserve earlier facets on almost every $j$-projection and supply a tangent ball along each. A local incidence count handles near-degenerate projections without inverting a poorly conditioned face map.

## 2. The universal lower bound

Use orthonormal coordinates $(x,y,z)\in\mathbb R^f\times\mathbb R^k\times\mathbb R$. For $x$ in the first-coordinate projection of $K$ and $p'\in B^k$ set
$$
 \Psi(x,p')=\max_{(x,y,z)\in K}(z+p'\cdot y),\qquad
 D(x,p')=\{y:\exists z,\ (x,y,z)\in K,\
                      z+p'\cdot y\ge\Psi(x,p')-h\},
$$
where $0<h<r/2$ and the maximum is in the fixed $x$ slice. Comparing two such near-optimizers in both maximizations gives
$$
                (p'-p'')\cdot(y-y')\ge-2h
       \qquad(y\in D(x,p'),\ y'\in D(x,p'')).
$$
At fixed $p'+y$ the coordinate $p'-y$ therefore varies over a set of diameter at most $\sqrt{8h}$. Also $|p'+y|\le1+R$. Changing variables to the sum and difference coordinates and applying Fubini gives
$$
               \int_{B^k}|D(x,p')|_k\,dp'\lesssim_{d,R} h^{k/2}.
$$
Measurability follows, for example, from compactness of the sections and the continuity of $\Psi$ on the interior of the projected $x$ domain times $B^k$, by concavity in $x$ and uniform Lipschitz continuity in $p'$. Boundary slices may be discarded. Equivalently the upper section height of $K$ over $(x,y)$ is upper semicontinuous, with value $-\infty$ on empty sections.

The full layer $L(p')$ in $K$ given by $z+p'\cdot y\ge\Psi(x,p')-h$ has $z$-intervals of length at most $h$. Thus
$$
                   \int_{B^k}|L(p')|_d\,dp'\lesssim_{d,R}h^{1+k/2}.
$$
For at least half the slopes its relative volume is at most $C_{d,r,R}h^{1+k/2}$. Project orthogonally to the $j$-plane spanned by the first $f$ axes and $(0,p',1)$; the coordinates are
$$
                         \left(x,\frac{z+p'\cdot y}{\sqrt{1+|p'|^2}}\right).
$$
If the layer is empty of samples the projected hull lies below the graph of $\Psi(\cdot,p')-h$ in unnormalized height, by concavity. At every $|x|\le r/2$ this removes a vertical interval of length $h/\sqrt{1+|p'|^2}$ from the projection, since the inscribed ball guarantees that much vertical thickness. Taking $h=c_{d,r,R}n^{-\beta}$ sufficiently small, each indicated good slope has an empty layer with probability bounded below in both sampling models.

For the floating body take the same $h$, so that the good layers have relative volume strictly less than $1/n$. A supergradient of the concave function $\Psi(\cdot,p')$ at any $|x|\le r/2$ gives an affine upper support there. Translating it down by $h$ cuts out a full cap contained in $L(p')$, so the same interval is absent from the floating-body projection up to endpoints.

Choose the original frame by Haar rotation and the slope independently uniformly on $B^k$. The resulting $j$-plane is Haar distributed. In the random case the expected fraction of frame-slope pairs with empty layer is bounded below. Since that fraction lies in $[0,1]$, with probability bounded below it is at least a fixed positive constant. On this event the Cauchy–Kubota formula, expressing $V_j$ as a dimensional constant times the Haar average of projected $j$-volume, gives relative deficit at least a constant times $h$. This proves (1) for all positive moments and the same averaging proves the floating assertion.

## 3. Recursive normal subdivisions

Write $S=S^{d-1}$, with chordal distance and spherical area $du$, and put
$$
                      a=k+\gamma,\qquad b=(d-1)-a=f-\gamma .
$$
In particular $0<b<f$. A **patch** will be a closed subset of $S\cap H$ inside a specified closed chordal ball in $S$, where $H$ is a linear subspace of codimension $f$ in $\mathbb R^d$. For a closed nonempty countable union $U$ of patches put
$$
                I(U)=\int_S\operatorname{dist}(u,U)^{-b}\,du .
$$
One full great $k$-sphere has finite cost because $b<f$; likewise a finite union.

Allow an initial polytope $Q$ containing zero, possibly $Q=\{0\}$, which is the choice for the indicated ball sandwich. Write $F_P(u)$ for the support face of $P$ at $u$. Start with $U_0$ a finite union of great $k$-spheres covering every normal where $\dim F_Q(u)\ge f$. This is possible by taking perpendiculars to every list of $f$ independent vertex differences of $Q$ and including one arbitrary great $k$-sphere.

Set
$$
 B_0=1,\qquad B_i=\exp[-i^2\log(i+1)]\ (i\ge1),\qquad c_i=B_{i-1}-B_i.
$$
The $B_i$ are scalars. We construct bodies $P_i$ between $B$ and $2B$ and nested closed sets $U_i$, with new patches $\mathcal W_i$ of radii $r_W$ at step $i$, so that for
$$
                     S_i=Q+\sum_{\ell=1}^i c_\ell P_\ell,\qquad S_0=Q
$$
the following hold:
$$
 \begin{aligned}
   &U_i=U_{i-1}\cup\bigcup_{W\in\mathcal W_i}W,\qquad
   \sum_{W\in\mathcal W_i} r_W^a+I(U_i)
                            \le C_{d,Q}(i+1)^f I(U_{i-1});\\
   &F_{P_i}(u)=\{u\} \qquad (u\in U_{i-1});\\
   &\operatorname{diam}F_{P_i}(u)\le C_d r_W \qquad(u\in W\in\mathcal W_i);\\
   &\dim F_{S_i}(u)< f \qquad (u\notin U_i).
 \end{aligned} \tag{3}
$$
For $u\notin U_{i-1}$ the face $F_{S_i}(u)$ will be a polytope with at most $C_{d,Q}^{\,i}$ vertices, and only countably many such faces occur.

### 3.1. A tangential body at the current scale

Use $\delta_\ell(u)=\operatorname{dist}(u,U_\ell)$ and fix $\eta=1/1000$. At stage $i$ abbreviate $\delta=\delta_{i-1}$. Take a maximal disjoint family of open chordal balls centered at points $s\notin U_{i-1}$ with radii $\eta\delta(s)$, and let $D_i$ be the centers. Such a family exists by the maximality principle, is countable by separability and is locally finite off $U_{i-1}$ by packing. Hence $T_i=U_{i-1}\cup D_i$ is compact. Maximality and the Lipschitz property of $\delta$ give
$$
                   \operatorname{dist}(w,T_i)\le3\eta\delta(w)
                            \qquad (w\in S).
 \tag{4}
$$
Indeed the ball at a missed center intersects a chosen one and their distances to $U_{i-1}$ are comparable within a factor two. Put
$$
                   P_i=\{x:s\cdot x\le1\text{ for every }s\in T_i\}.
$$
Its boundary point along a ray of unit direction $w$ is
$x=w/(1-\operatorname{dist}(w,T_i)^2/2)$
by the chordal identity. In particular $B\subset P_i\subset2B$. If $x$ has unit support normal $u$, then $u\cdot x\ge1$, implying
$$
                    |u-w|\le\operatorname{dist}(w,T_i)
                                    \le3\eta\delta(w).
 \tag{5}
$$
Therefore $|x-u|\le C\eta\delta(u)$, by (4)–(5) and the radial formula. This proves the singleton assertion in (3).

For $u\notin U_{i-1}$, (5) implies $w\notin U_{i-1}$ for every $x\in F_{P_i}(u)$. Every active constraint at $x$ comes from a nearest point of $T_i$ to $w$, hence from a center of $D_i$ within $3\eta\delta(w)$ of $w$. Only finitely many such centers occur. Near $x$ these active constraints suffice: they are isolated in $T_i$, and removing them leaves a compact set of strictly slack constraints. At an extreme point of the face they must span $\mathbb R^d$, since otherwise a short two-sided segment orthogonal to them would lie in $P_i$ through the point and therefore in the face. Thus each such extreme point is determined by $d$ independent active equations.

### 3.2. Controlling previous faces locally and recording all rank gains

For $s\in D_i$ put $r_s=8\eta\delta(s)$. The closed balls of radius $r_s$ cover $S\setminus U_{i-1}$ by (4). If $|u-s|\le r_s$ and $1\le\ell\le i$, then
$$
       |u-s|\le8\eta\delta_{\ell-1}(s),\qquad u\notin U_{\ell-1}.
$$
Apply (5) at stage $\ell$ to each $x\in F_{P_\ell}(u)$. Its active centers lie within $20\eta\delta_{\ell-1}(s)$ of $s$: add the distances from $s$ to $u$, then to $w=x/|x|$, then to the active center, using
$\delta_{\ell-1}(w)\le(1+8\eta)\delta_{\ell-1}(s)/(1-3\eta)$.
There are at most $C_d$ such centers at that stage by disjoint-ball packing, since their distances to $U_{\ell-1}$ are all comparable to $\delta_{\ell-1}(s)$.

For each $\ell$ take the list of all solutions of $d$ independent equations from these centers. Its cardinality is at most $C_d$. For every $u$ in the ball about $s$, all extreme points of $F_{P_\ell}(u)$ are on this list by §3.1. The face is the convex hull of its extreme points, so it is a polytope. The face of a Minkowski sum is the sum of its faces. Consequently $F_{S_i}(u)$ is a polytope with at most $C_{d,Q}^{\,i}$ vertices, each a sum from the corresponding finite lists including $Q$. Taking the countable union over centers proves the countability assertion.

Collect all pair differences **within each list**, including the fixed vertex list of $Q$. This gives at most $C_{d,Q}(i+1)$ vectors. For every $f$ independent ones put $H$ equal to the perpendicular of their span and add the nonempty patch
$$
                     W=S\cap H\cap\overline B_S(s,r_s)
$$
to $\mathcal W_i$, with $r_W=r_s$. There are at most $C_{d,Q}(i+1)^f$ such patches per center. They accumulate only on $U_{i-1}$ by local finiteness and the choice of radii, so adjoining them gives a closed set $U_i$. The face-diameter bound for $P_i$ on these patches follows from $|x-u|\le C\eta\delta(u)$.

If the accumulated face at $u\notin U_{i-1}$ has dimension at least $f$, its direction space is spanned by differences of the individual faces, since each coefficient is positive. Thus $f$ independent differences just listed annihilate $u$, which places $u$ on a new patch. This proves the rank assertion of (3). Extra patches with no rank gain are harmless.

### 3.3. Summing the patch costs

The disjoint balls about $s$ have area comparable to $r_s^{d-1}$ and $\delta$ is comparable to $\delta(s)$ on them. Hence
$$
                      \sum_{s\in D_i} r_s^a\le C_d I(U_{i-1}).
$$
At a point $u$ whose nearest point of $U_i$ is in $U_{i-1}$ the distance is unchanged. If a nearest point is on a patch at $s$ and $\delta_i(u)\ge r_s$, then
$\delta(u)\le\delta_i(u)+r_s+\delta(s)\le C\delta_i(u)$.
If instead $\delta_i(u)<r_s$, then $u$ is within $2r_s$ of $s$ and $\delta_i(u)^{-b}$ is at most the inverse $b$-power of its distance to the whole great $k$-sphere of the chosen patch. The latter integrates over this ball to at most $C_d r_s^{d-1-b}$: use a smooth chart at a point of the patch, with $k$ tangential and $f$ transverse coordinates, and integrate $|z|^{-b}$ in the latter, using $b<f$. All chart bounds are uniform by rotation and the smallness of $r_s$. Summing over the patches and using the preceding per-center count proves (3). In particular
$$
                     \sum_{W\in\mathcal W_i} r_W^a
                                  \le\exp(C_{d,Q} i\log(i+1)).
 \tag{6}
$$

## 4. Projected facets of the fixed body

Put
$$
                        K=Q+\sum_{i\ge1} c_i P_i .
$$
The set of all such series is compact and convex by absolute convergence and compactness of the summands. We have $Q+B\subset K\subset Q+2B$. Support functions add, and faces add even in the infinite sum since all individual support deficits are nonnegative. For each $i\ge0$ the tail after $S_i$ contains $B_i B$ and is contained in $2B_i B$. At every $u\in U_i$ it has singleton support point $B_i u$ by (3).

Let $E$ be a Haar-random $j$-plane, $\pi=\pi_E$. Almost surely $E$ meets each of the countably many $(k+1)$-dimensional linear subspaces of the patches, including the initial ones, in exactly a line, since $j+k+1=d+1$. Fix such an $E$. Then $U_i\cap E$ on the unit sphere is countable. At a normal $u\in E$, $F_{\pi S_i}(u)=\pi F_{S_i}(u)$.

For $i\ge1$ the boundary of the full-dimensional projection $\pi S_i$ is covered up to $(j-1)$-area zero by its facets, meaning exposed faces of dimension $f$. Indeed for $u\notin U_i$ only countably many full support faces are possible, each of dimension less than $f$ by (3). For $u\in U_i\cap E$ there are only countably many normals. All boundary points lie on support faces; those of dimension less than $f$ cost zero in this countable covering. The facets are polytopes: taking the first level at which $u$ enters $U_i$, the face there is a polytope by §3.2 (or a face of $Q$ initially), and all later summands at this normal are singletons.

Each facet normal thus has a first level $i\ge0$, with $u\in U_i\setminus U_{i-1}$ for $i\ge1$, or $u\in U_0$ initially. Its facet is merely translated at all later levels and in $\pi K$. For the initial level use the projection of $Q$; we take $Q=\{0\}$ or a full-dimensional polytope. The surface areas of $\pi S_i$ converge to that of $\pi K$ by Hausdorff continuity of intrinsic volumes. Since the facets persist, the resulting countable facets of $\pi K$ cover its boundary up to area zero. Indeed the sums of their areas increase to the full surface area, and distinct facets meet only in lower-dimensional sets. The total area at levels after $N\ge1$ is at most $C_{d,Q} B_N$: we have $c_1 B\subset S_N$ and
$$
             S_N\subset K\subset S_N+2B_N B
                          \subset (1+2B_N/c_1) S_N .
$$
Use monotonicity and homogeneity of the surface area of the projections. In the case $j=2$ this bookkeeping also follows from classical Minkowski additivity of planar perimeter.

Radial pyramids from the origin to the listed facets of $\pi K$ therefore cover the projected body up to volume zero. For example the boundary is a finite union of Lipschitz charts and rays to a surface-null set have zero volume by the Lipschitz parametrization with a radial factor. Distinct facet interiors give disjoint pyramid interiors. The tail pyramids have total volume at most $C_{d,Q}B_N$ by the uniform diameter bound.

Fix a facet first arising at level $i\ge1$ and any new patch $W$ containing its normal $u$. The preceding face in $S_{i-1}$ has dimension less than $f$ by (3), or by construction of $U_0$. In $E\cap u^\perp$ there is therefore a direction orthogonal to that preceding projected face. The thickness of the facet in this direction is at most $C_d c_i r_W$ by (3), because only the summand at level $i$ can contribute to it. In particular every $f$-simplex in the projected facet has $f$-volume at most
$$
                              C_{d,Q} c_i r_W .
 \tag{7}
$$
The facet can be covered up to area zero by at most $C_{d,Q}^{\,i}$ nondegenerate simplices on its vertices, using all $(f+1)$-subsets if necessary and increasing the constant in §3.2. This uses only the count of vertices; no conditioning estimate on their projection is assumed.

## 5. The retained ball and the loss on one simplex

For a projected facet simplex as above lift its vertices to $z_0,\ldots,z_f\in F_K(u)$ and put $T=\operatorname{conv}(z_0,\ldots,z_f)$. The projected simplex has $f$-volume $A>0$, so the lifted one has volume at least $A$. From the support point and inclusion for the tail after $S_i$ we have
$$
                           T+B_i(B-u)\subset K .
 \tag{8}
$$
Indeed each point of $T$ uses the fixed tail contribution $B_i u$, which may be replaced by any point of $B_i B$. The same proof works for initial facets with $i=0$.

Let $z=\sum_{\ell=0}^f s_\ell z_\ell$ have barycentric coordinates $s_\ell>0$ summing to one. Relabel so $s_0$ is a largest coordinate. For $0<v<1/2$ set $y=(1-v)z$. Then
$$
           |(K-y)\cap(y-K)|_d
                 \ge c_d A\!\left(\prod_{\ell=1}^f s_\ell\right)
                            v^{1+k/2}B_i^{k/2}.
 \tag{9}
$$
The simplex permits independent variations by $\pm c_d s_\ell(z_\ell-z_0)$ simultaneously, compensating in the largest coordinate and taking $c_d$ sufficiently small. Use this variation inside $(1-v)K$, with factor $1-v$. If $v\le B_i$, also use the ball of (8) by adding the displacement $-vu/4+\xi$ before multiplying by $1-v$, where $\xi$ is perpendicular to $u$ and the lifted simplex directions and $|\xi|\le\sqrt{B_i v}/2$. This is possible since $(B_i-v/4)^2+B_i v/4\le B_i^2$. In $vK$ use $vB$ to restore the normal shift and allow an independent normal interval of half-length $v/2$. The $k$ transverse, one normal and $f$ simplex directions give (9) by the orthogonal product and the lifted volume bound. When $v>B_i$, simply take the $v$-ball in the directions perpendicular to the simplex in addition to the simplex variations, since $v\ge\sqrt{vB_i}$. For $v\ge1/2$ a centered ball of radius $1/2$ suffices.

If the symmetric volume at $y$ is $M$, a full miss has probability at most $C_d\exp(-c_{d,Q}n M)$. Normalize the symmetric set by its central John ellipsoid and prescribe hits in fixed small balls about an interior simplex strictly enclosing zero. Each ball has preimage volume at least a dimensional multiple of $M$, so a union bound applies in either model. A projected miss at $\pi y$ implies the full miss. Every cap containing $y$ also captures at least $M/2$ by symmetry. Thus the projected floating miss indicator at $1/n$ or $2/n$ obeys the same exponential upper bound with adjusted constants. This does not identify the projection of a floating body with a floating body of a projection.

For random samples use Minkowski's integral inequality on the pointwise loss for $p\ge1$ (only the constants in the exponential bound change), and the first moment for $0<p<1$. The radial parametrization $(s_1,\ldots,s_f,v)\mapsto(1-v)\pi z$ has volume Jacobian
$$
                         (1-v)^f h_K(u)\, f! A\le C_{d,Q} A .
$$
Integrating in $v$ with (9), using $\int_0^\infty e^{-w v^{1/\beta}}dv=C_\beta w^{-\beta}$, and then integrating the barycentric coordinates, costs at most
$$
                        C_{d,p,Q} n^{-\beta} B_i^{-\gamma} A^\gamma
 \tag{10}
$$
per simplex, apart from an exponentially small total on $v\ge1/2$ treated directly on the projected body. Indeed $\prod_{\ell=1}^f s_\ell^{-\beta}$ is integrable since $\beta<1$, and there are only $f+1$ choices of largest coordinate. This estimate is valid even for arbitrarily nearly collapsed projected simplices.

## 6. Summation and density

For the initial level there are only a bounded number of projected facets and simplices, so their contribution is $O_{d,p,Q}(n^{-\beta})$. Each later patch contributes at most two intersection directions for almost every $E$. The probability of intersecting it is at most $C_d r_W^k$: intersection requires its spherical ball center to have distance at most $r_W$ from $E$, and the squared distance has the beta distribution with parameters $k/2,j/2$ by normalization of independent Gaussian coordinates. Thus (6), (7) and (10), including the at most exponential number of simplices, give total integrated cost at level $i$
$$
 \begin{aligned}
       &\le C_{d,p,Q} C_{d,Q}^{\,i}
         n^{-\beta}(c_i/B_i)^\gamma
                           \sum_{W\in\mathcal W_i} r_W^{k+\gamma}\\
       &\le C_{d,p,Q} n^{-\beta}\exp(C_{d,Q} i\log(i+1)).
 \end{aligned}
$$
Indeed $\log(B_{i-1}/B_i)=O(i\log(i+1))$. One can use the measurable patch-hit upper bounds directly, without measurable choices of lifts or projected simplices across planes.

Take $N=\lceil 3\sqrt{\log n/\log\log n}\rceil$ for $n$ sufficiently large. Then $B_N\le n^{-2}$. Use the trivial pointwise bound one for the loss on all tail pyramids, of total volume $O_{d,Q}(B_N)$ by §4. Summing through $N$ and using the Cauchy–Kubota formula with Minkowski again if necessary proves (2), since $V_j(K)$ is bounded below. For the ball sandwich use $Q=\{0\}$.

Finally, given any full-dimensional polytope $Q_*$ containing zero in its interior, take $Q=M Q_*$ in this construction and then scale the result by $1/M$. It lies between $Q_*$ and $Q_*+(2/M)B$, and its relative deficits are unchanged by the homothety. Translation and approximation by polytopes give the stated density. $\square$

## 7. Corollary: both sharp powers on one generic body

Use also the [companion theorem on the worst intrinsic-volume deficit](PROOF.md). In the Hausdorff space of volume-one convex bodies in $\mathbb R^d$, $d\ge3$, there is a dense $G_\delta$ family such that for each member $K$, every $1<j<d$, and every deficit in §1, the set of subsequential limits of
$$
                  \frac{-\log D_j(K,n)}{\log n}
$$
is exactly
$$
             \left[\frac{2}{2d-j+1},\,\frac{2}{d-j+2}\right].
$$
For each $j$ the two endpoints can be realized on two subsequences common to both random models, every fixed $0<p<\infty$, and the floating model. Neither subsequence is required to work across different indices. Compare the category argument for expected face numbers in [Bárány 1989, Corollary 3, printed p.673](https://www.renyi.hu/~barany/cikkek/34.pdf#page=3).

Write $\alpha,\beta$ for the left and right endpoints. The companion upper bound $D_j\lesssim n^{-\alpha}$ and (1) constrain all limits to this interval. Examples with the fast bound (2) are dense by §6 and volume normalization. Examples with $D_j\gtrsim_K n^{-\alpha}$ are dense as well. Indeed approximate by a polytope $Q$ and add a tiny fixed multiple of the rotated product $P=B^j\times[-1,1]^{d-j}$ from §3 of the worst-deficit proof, placing its central normal inside the normal cone of a vertex $q$ of $Q$. On a smaller open patch that vertex has a uniform support gap over the other vertices. Thus each height-$h$ cap of $Q+\epsilon P$ there lies in the translate by $q$ of the corresponding height-$h$ cap of $\epsilon P$, enlarged by $O_Q(h)$: the total weight of other vertices in the first summand is $O_Q(h)$. Its widths are still $O_{Q,\epsilon}(h)$ in the longitudinal and cube directions and $O_{Q,\epsilon}(\sqrt h)$ in the remaining $j-1$ directions. The projected boundary layers of that proof translate by $\pi_E q$ and scale by $\epsilon$, so their volume lower bound of order $h$ on an open family of planes persists. The same empty-cap proof and second-moment upper bound give the slow order for every fixed positive moment by Paley–Zygmund, and the cap proof for floating works also at $1/(2n)$. Normalize by homothety again.

For fixed $n$ the random moment deficits are continuous in the body by total-variation convergence of uniform laws, coupling and local boundedness of diameters, also conditioning on the Poisson count. The halfspace depths differ uniformly by at most the total-variation distance, so $K[2/n]\subset K'[1/n]\subset K[1/(2n)]$ for $K'$ sufficiently close to $K$. Thus strict bounds from the two slack floating levels persist at $1/n$ on neighborhoods by monotonicity and continuity of $V_j$.

For each $j$ and integer $m\ge2$ take the union of such neighborhoods on which at some $n>m$ both random deficits at $p=m$ and the floating deficit are below $n^{-\beta+1/m}$. Take a separate union for the three deficits above $n^{-\alpha-1/m}$, using $p=1/m$. Both unions are open dense by the constructions. The volume-one Hausdorff space is complete by compact-set completeness and continuity of volume on convex bodies. Baire's theorem and monotonicity of moment norms give the common endpoint subsequences. Finally each deficit is nonincreasing in $n$ by nested sampling or nested floating bodies. Hence the displayed logarithmic exponent can decrease in one step by at most $o(1)$, since it is bounded and $\log n/\log(n+1)\to1$. Downward crossings give every intermediate limit. $\square$
