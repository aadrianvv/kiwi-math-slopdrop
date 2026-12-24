# Santaló's planar mean-normal extremum: the relaxation is compact and its value is strictly below 12

Research proof, 19 December 2026. Companion to the explicit hexagon for Domokos–Lángi Question 1; not a computation of the maximum or a claim that the original mean attains its supremum.

Write $n(K)$ for the mean number of inward normals through an area-uniform point of a planar convex body, with the original originating-point convention. At an arclength-typical boundary point $q$ let $\nu(q)$ be the unique outward unit normal, and let $\ell_K(q)$ be the length of the portion of the inward ray $q-t\nu(q)$ in $K$. Define
\[
  \Psi(K)=\frac{2}{|K|}\int_{\partial K}\ell_K(q)\,ds(q).
\]

**Theorem.** The functional $\Psi$ is continuous at every full-dimensional planar convex body for Hausdorff convergence, satisfies $n(K)\le\Psi(K)$ for all such bodies (without regularity), and equals $n(K)$ for polygons. In particular
\[
   \frac{4\pi}{\pi-\sqrt3}\ \le\ \sup_K n(K)=\max_K\Psi(K)\ <\ 12 .
\]
Moreover, writing $w_{\min}$ for the minimum width and $D$ for the diameter,
\[
  n(K)\le\Psi(K)\le 8+C(w_{\min}/D)^{2/5}
\]
for a universal $C$. Thus every diameter-normalized near-maximizing sequence stays full-dimensional in the limit. The lower bound is approached by polygons, and also by analytic positively curved bodies in the sense that their supremum is at least this value. Such analytic bodies with $n(K)>8$ can even approach a disk in $C^1$ support norm.

[Domokos–Lángi 2014, Introduction, Table 2 and §4](https://arxiv.org/pdf/1406.0813) credits Santaló for the 1944 general extremal question and Hann and Hug for the bounds $12$ (arbitrary planar) and $8$ (centrally symmetric planar). Their Question 1 explicitly asks whether the number $8$ can be exceeded. The companion hexagon settles that literal question; here the new bounds and compactness concern the actual supremum. The normal-map/area-formula method is theirs and their predecessors'; the thin estimate and the resulting extremal conclusion below are separate. No claim is made about equality at the Reuleaux value.

## 1. An exact arbitrary-body normal formula

Let $C=K+B^2$ be the unit outer parallel body and parametrize its boundary counterclockwise by arclength $s$ on a circle of length $L$. Denote its point by $z(s)$ and its unique outward unit normal by $\nu(s)=z(s)-\pi_K(z(s))$, where $\pi_K$ is Euclidean metric projection. Both $\pi_K$ and its residual are $1$-Lipschitz. Set $e(s)=J\nu(s)$ for the positive right-angle rotation $J$, and $q(s)=z(s)-\nu(s)$. Every base/normal pair $(q,\nu)$ of $K$ occurs exactly once in this parametrization because $q+\nu$ is at distance one with projection $q$. The parallel boundary is $C^{1,1}$, $z'=e$, and, a.e.,
\[
  \nu'=b e,\qquad q'=a e,\qquad a=1-b,\qquad 0\le b\le1 .
\]
Here the inequalities follow from convex turning of the normal and the Lipschitz bound. These facts also follow directly from the distance-to-$K$ gradient on the level one.

On the normal map $(s,t)\mapsto q(s)-t\nu(s)$, $0\le t\le D$, the absolute area Jacobian at differentiability points is $|a-tb|$. Its images of the nondifferentiability set and the zero-Jacobian set both have measure zero, by Lipschitzness and the area formula, respectively. For an interior target $p$ outside those images, its normals are exactly the zeros of $g_p(s)=(q(s)-p)\cdot e(s)$; indeed at any zero $q(s)-p=t\nu(s)$ for $t>0$ by the strict support inequality. At those zeros $g_p'=a-tb\ne0$. They are isolated, finite by compactness, and have alternating crossing signs. Therefore half the normals have $a-tb>0$. A ray reaching $p$ in the interior always has $t<\ell_K(q,\nu)$, the endpoint travel length for that parameter. The area formula with multiplicity gives
\[
  n(K)=\frac{2}{|K|}\int_0^L\int_0^{\ell_K(q(s),\nu(s))}(a(s)-t b(s))_+\,dt\,ds.       \tag{1}
\]
Any image points on $\partial K$ in this domain can be ignored in the area formula. The inequality $(a-tb)_+\le a$ and arclength pushforward by $q$ give $n(K)\le\Psi(K)$: $a(s)\,ds$ pushes to surface length of $K$, since the length Jacobian of $q$ is $a$, and at every regular boundary point its normal and hence its preimage are unique. The nonregular boundary set of a convex curve is length-null. For a polygon the unit outer offset has straight segments over edges, where $(a,b)=(1,0)$, and circular arcs over vertices, where $(a,b)=(0,1)$. Thus equality holds for all polygons. In particular an edge $[p_0,p_1]$ contributes $2|K\cap S_e|$ to $|K|n(K)$, with $S_e$ its perpendicular projection strip.

## 2. Continuity of the relaxed functional

For full-dimensional $K_j\to K$, use the unit outer parallel curves. Fix an origin interior to $K$ and start each curve at its intersection with a fixed ray from the origin. Parametrize them positively on a common parameter circle of circumference one at constant speeds $L_j$. Radial convergence gives convergence of starting points and the Cauchy perimeter formula gives $L_j\to L$. The curves $z_j$ and their Gauss normals $\nu_j=z_j-\pi_{K_j}(z_j)$ are uniformly Lipschitz. Every simultaneous uniform subsequential limit lies on $\partial(K+B^2)$, has its Gauss normal there by uniqueness of the nearest point, and satisfies $z'=LJ\nu$ by passing to the integral of $z_j'=L_jJ\nu_j$. Its initial point and total length therefore give the canonical one-turn parametrization of the limiting curve. Hence $z_j,\nu_j,q_j$ converge uniformly.

The scalar measures $\mu_j=|q'_j|\,ds$ (now on the unit parameter circle) converge weakly to $\mu=|q'|\,ds$. Indeed $Dq_j$ converge weakly as vector measures by uniform convergence and uniform variation bounds, and $q'_j\cdot J\nu_j=|q'_j|$ a.e.; the test vector $J\nu_j$ converges uniformly. For any sequence $s_j\to s$ with $q(s)$ regular, the inward chord lengths at the corresponding pairs converge: the upper bound follows by compactness, and for the lower bound every point strictly between the endpoints of the limiting chord is in the interior. For the latter, a short segment after the regular base is interior by the strict support slack in directions bounded away from its unique normal and by the inward shift for nearby directions; the rest before the far endpoint follows from convexity. A point on such a strict interior segment persists inside the approximants. By the arclength pushforward in §1, $q(s)$ is regular for $\mu$-a.e. $s$. After normalizing $\mu_j,\mu$ by their total masses (which converge), the standard coupling of weakly convergent probability measures on a compact metric space and bounded convergence now give $\int\ell_{K_j}\,d\mu_j\to\int\ell_K\,d\mu$. The denominator area is continuous as well.

Every planar convex body is a Hausdorff limit of polygons. Sections 1–2 show simultaneously that $\sup_K n(K)=\sup_K\Psi(K)$ and that $n(P_j)\to\Psi(K)$ for every polygon approximation $P_j\to K$ of a full-dimensional limit. The latter is not continuity of $n$ on arbitrary sequences.

## 3. Uniform control of thin polygons and of all thin bodies

For a polygon normalized to diameter one choose its diameter as the segment from $(0,0)$ to $(1,0)$, let $\delta$ be the width perpendicular to it, and rescale the vertical coordinate by $1/\delta$, followed by a vertical translation. The result is a polygon $R\subset[0,1]^2$ of area $A\in[1/2,1]$: it contains a horizontal segment of length one, and triangles from that segment to the top and bottom have total area $1/2$. Write its upper/lower height functions as $U,L$ and $g=U-L$; $g$ is concave, and the total variations of the horizontal and vertical coordinates around the boundary are each two. An edge of $R$ with displacement $(a,b)$ corresponds to displacement $(a,\delta b)$ physically. Its transformed strip is defined by the extremes of the linear functional $a x+\delta^2 b y$ on that edge. All areas in this argument are in the transformed coordinates, which leave the ratios in (1) unchanged.

Take $\delta$ small and put $\eta=\delta^{1/5}$, $E=\delta/\eta$, and $s_0=\sqrt E$. For the first class $|a|\ge\eta\delta|b|$, orient each edge with $a>0$. At an initial endpoint $(x_0,y_0)$ the shear
\[
  X=x+\beta(y-y_0),\qquad \beta=\delta^2 b/a
\]
has displacement at most $E$, determinant one, and carries the strip to $X\in[x_0,x_0+a+\beta b]$. The sum of extra lengths $\beta b$ is at most $2E$ since $|\beta|\le E$ and $\sum|b|=2$. In the interior range $2s_0\le X\le1-2s_0$, the vertical section of the sheared $R$ has length at most $g(X)+2E/s_0$: each original $x$ is within $E$ of $X$, and the convex/concave height graphs, both valued in $[0,1]$, are $1/s_0$-Lipschitz on $[s_0,1-s_0]$. Elsewhere the length is at most one. The base intervals $[x_0,x_0+a]$ overlap with multiplicity at most two a.e., since a generic vertical line crosses only two polygon edges. Their total contribution is at most $2A+8s_0+4E/s_0$, plus the extra interval area at most $2E$. So the first class contributes at most $2A+O(\delta^{2/5})$.

For the other class $|a|<\eta\delta|b|$, the strip at each fixed $x$ has $y$-length $|b|+a^2/(\delta^2|b|)\le(1+\eta^2)|b|$. Let $\tau=\eta\delta$. Now the **transformed polygon's** outer normals to these edges are within slope $\tau$ of the two horizontal directions. Comparing support values to a point at $x=1$ or $x=0$ shows that the edges lie, respectively, in the end slabs $x\ge1-\tau$ or $x\le\tau$. On each side the relevant angular cone is one interval of the turning normal, so the edges have a common monotonic direction in $y$, and their total $|b|$ is bounded by the vertical height range of that end slab. At the right, move any two points in the slab towards a fixed point at $x=0$ along segments of $R$ until $x=1-2\tau$; the change in each $y$ is at most $2\tau$. Hence its height range is at most $g(1-2\tau)+4\tau$. The left end similarly gives $g(2\tau)+4\tau$. Concavity yields $g(2\tau)+g(1-2\tau)\le 2A/(1-4\tau)$. Thus the second class contributes at most
\[
  (1+\eta^2)\left(\frac{2A}{1-4\tau}+8\tau\right)=2A+O(\delta^{2/5}).
\]
Using $A\ge1/2$ and the strip integral gives $n(P)\le8+C\delta^{2/5}$ for polygons; a universal increase in $C$ handles non-small $\delta$ by the known upper $12$. In similarity-invariant form the perpendicular width of any diameter direction is at most twice the minimum width: its angle from a direction perpendicular to a minimizing width-axis has sine at most $w_{\min}/D$, and resolving the new width in those two old axes gives at most $w_{\min}+D(w_{\min}/D)$. Diameter and minimum width are continuous in Hausdorff distance. Approximation by polygons and §2 now prove the stated bound for $\Psi$ on all convex bodies.

## 4. Lower bound, compactness, and the strict gap

For a planar body $K$ of constant width $w$, every regular outward normal has opposite support point exactly $q-w\nu$ (the separation projected on $\nu$ is $w=$ diameter), so $\ell_K=w$. Barbier's theorem gives $\Psi(K)=2\pi w^2/|K|$. For comparison, Domokos–Lángi's table gives the constant-width upper bound $2\pi/(\pi-\sqrt3)$ for $n$ itself; the relaxation is a different functional and the approximating polygons need not have constant width. The Reuleaux triangle of width $w$ has area $(\pi-\sqrt3)w^2/2$, giving the lower bound by polygon approximation. Under the simple-polytope analytic smoothing in the explicit-hexagon companion, the normals of an arbitrary polygon persist at almost every area target by the independent active-facet calculation, so the same lower bound holds for the supremum over analytic positive-curvature bodies. Alternatively the strict edge-foot minima suffice in the plane. For examples near the disk first take the constant-width support $1+\epsilon\cos3\theta$ with $0<\epsilon<1/8$, whose area is $\pi(1-4\epsilon^2)$ and whose $\Psi$ equals $8/(1-4\epsilon^2)>8$. For each $\epsilon$, approximate with polygons and then analytic positive-curvature bodies closely enough to keep $n>8$. Choose Hausdorff errors tending to zero. A smooth support $h$ with $\|h-1\|_\infty\le\delta$ satisfies $|h'|^2\le(1+\delta)^2-(1-\delta)^2$ by its supporting point $h\nu+h'e\in(1+\delta)B^2$. Thus these supports approach that of the disk in $C^1$.

Normalize a maximizing sequence for $\Psi$ by translations and similarities to diameter one in a fixed ball. A Hausdorff subsequence exists by Blaschke compactness. Its limit cannot be a segment by §3 since the supremum is greater than eight, and cannot be a point by the diameter. By §2 it maximizes $\Psi$. On the other hand,
\[
 \Psi(K)\le \frac{2}{|K|}\int_{\partial K} h_{K-K}(\nu)\,ds
      =\frac{2|K-K|}{|K|}
      \le12 .
\]
The first step uses chord length at most the directional width; the identity follows from the mixed-area formula, or by evenness and additivity of surface area measure in dimension two. The last step is planar Rogers–Shephard, with equality only for a triangle. At a triangle $\Psi=n\le6$ by the three strip formula, so a relaxed maximizer cannot have value 12. This proves a strict universal gap without claiming an explicit optimal constant or attainment of the original $n(K)$.