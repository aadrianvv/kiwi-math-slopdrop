# The higher-dimensional Sylvester convex-position asymptotic

Research draft, 13 December 2026. Proposed proof, not independently certified.

## Statement

Let $d\ge2$ be fixed, $K\subset\mathbb R^d$ a compact convex body with nonempty interior, and $P_n$ the convex hull of $n$ independent uniform points in $K$. Write $p(n,K)$ for the probability that **all** $n$ points are vertices. For a full-dimensional compact convex set $L$, put

$$
\Omega(L)=\int_{\partial L}\kappa_L(x)^{1/(d+1)}\,d\mathcal H^{d-1}(x),
\qquad A(K)=\sup_{L\subset K}\Omega(L),
$$

using generalized Gauss curvature, and set $\Omega=0$ on lower-dimensional compact convex sets. The supremum ranges over nonempty compact convex subsets. Write

$$
m=d-1,\qquad a=2/m,\qquad p=m/(m+2)=(1+a)^{-1}.
$$

**Theorem.** There is $0<c_d<\infty$, depending on dimension alone, such that

$$
\boxed{\displaystyle
\lim_{n\to\infty} n^{2/(d-1)}p(n,K)^{1/n}
=\frac{c_d}{|K|}\,A(K)^{(d+1)/(d-1)}.}
$$

This is [Bárány (1999), §3, p. 2023, equation (3.1)](https://www.renyi.hu/~barany/cikkek/79.pdf#page=5), also stated just after (2) in [Bárány (2001), p. 74](https://www.renyi.hu/~barany/cikkek/83.pdf#page=2). The planar case is his theorem, with $c_2=e^2/4$. The 2001 bounds give the correct order in higher dimensions. Here $c_d$ is characterized by a local configuration volume, not evaluated numerically. This is a fixed-dimensional large-sample problem, not the extremal simplex problem at $n=d+2$.

In fact let $\mathcal K(K)$ be the compact Hausdorff space of nonempty compact convex subsets of $K$. For $\mathcal D\subset\mathcal K(K)$ Borel let $V_n(\mathcal D)$ denote the Lebesgue volume of **ordered** $n$-tuples in $K$ in convex position with hull in $\mathcal D$. We prove

$$
\begin{aligned}
\limsup_n n^a V_n(F)^{1/n}&\le c_d\sup_{L\in F}\Omega(L)^{1/p}
&& (F\text{ closed}),\\
\liminf_n n^a V_n(G)^{1/n}&\ge c_d\sup_{L\in G}\Omega(L)^{1/p}
&& (G\text{ open}).
\end{aligned}\tag{1}
$$

The supremum of an empty family here is zero. Thus conditionally on convex position there is a Hausdorff large deviation principle of speed $n$ and rate $p^{-1}\log(A(K)/\Omega(L))$. In particular the hull concentrates exponentially near the **set** of maximizers. No uniqueness hypothesis is used.

The point of the proof is that the local entropy constant need not be known. Replicating configurations separated by narrow gaps makes a local limsup available for all large sample sizes. The reverse bound uses almost-everywhere quadratic expansions, with a separate estimate for points over sets of small projected area. This last estimate matters even when the omitted set is dense before choosing the finite cover.

## 1. Three counting facts

Use $\overline C(v)=\limsup_n n^a v_n^{1/n}$ for a nonnegative volume sequence, and $\underline C$ for the liminf. Multiplying the volume by $J^n$ multiplies either quantity by $J$.

**Multinomial allocation.** For finitely many classes of ordered configurations with volumes $v_{i,k}$, set $v_{i,0}=1$. If all the $n$-point configurations under consideration can be assigned to these classes point by point, each resulting subtuple admissible in its class, then

$$
v_n\le \sum_{\sum k_i=n}\frac{n!}{\prod_i k_i!}\prod_i v_{i,k_i},
\qquad
\overline C(v)^p\le \sum_i\overline C(v_i)^p. \tag{2}
$$

Conversely, if arbitrary configurations from disjoint classes can be put together and every labeling is admissible, then $\underline C(v)^p\ge\sum_i\underline C(v_i)^p$, provided each class used has positive lower constant. It suffices in this direction to realize a single allocation with limiting positive proportions proportional to the $p$-th powers of the lower constants.

Indeed for $b_i>\overline C(v_i)$ one has $v_{i,k}\le D_i b_i^k k^{-ak}$ for $k\ge1$, with $D_i\ge1$ independent of $k$. The multinomial coefficient is at most $\prod_{k_i>0}(n/k_i)^{k_i}$. Writing $\lambda_i=k_i/n$, the normalized root of each term is at most $(\prod D_i)^{1/n}$ times

$$
\prod_{\lambda_i>0}\left(\frac{b_i}{\lambda_i^{1/p}}\right)^{\lambda_i}
\le \left(\sum_i b_i^p\right)^{1/p}.
$$

There are polynomially many allocations. For the other direction use $0<b_i<\underline C(v_i)$, $\lambda_i\to b_i^p/\sum b_j^p$, and Stirling's formula. Let the $b_i$ approach the stated bounds.

**Small projections.** In fixed bounded coordinates $(x,z)\in\mathbb R^m\times\mathbb R$, suppose $x_i\in E$ and each point of a configuration has a lower supporting plane of slope bounded by $M$, that is,

$$
 z_j\ge z_i+s_i\cdot(x_j-x_i),\qquad |s_i|\le M.
$$

Then the volume sequence of such configurations satisfies

$$
\overline C(v)\le D|E|_m, \tag{3}
$$

where $D$ depends only on dimension, the coordinate box and $M$. Indeed the points lie on the graph of $f(x)=\max_i(z_i+s_i\cdot(x-x_i))$. On a fixed closed base box this function is uniformly bounded and $M$-Lipschitz. The family of graphs has a sup-norm $t$-net of size at most $\exp(D_1t^{-m/2})$ for $0<t\le1$. To see this, truncate the epigraph over the box at a fixed top height and apply [Bronshtein's Hausdorff entropy theorem](https://doi.org/10.1007/BF00967858) in dimension $m+1$. Choose a representative of the family in each occupied net ball. Two such epigraphs at Hausdorff distance $r$ have bottom functions at sup distance at most $(1+M)r$, by comparing each bottom point with a nearby point in the other epigraph and reversing roles. Thus $v_n\le\exp(D_1t^{-m/2})(2t|E|_m)^n$; use $t=n^{-a}$.

In particular, for arbitrary configurations in convex position in a fixed unit cube, $\overline C$ is finite. Choose a strict exposing normal for each point and sort by its largest absolute coordinate and sign. After one of $2d$ coordinate choices every class has lower supports with slopes bounded by $\sqrt m$; apply (3) and (2). By affine change of variables, for any parallelepiped $B$ the bound becomes $D_d|B|$.

**Paraboloid configurations.** Set $Q=(-1/2,1/2)^m$ and $q(x)=|x|^2/2$. Let $Z_n(t)$ be the volume of ordered tuples with $x_i\in Q$, $|z_i-q(x_i)|<t$, and slopes $s_i$ such that

$$
|s_i-x_i|<t,\qquad z_j>z_i+s_i\cdot(x_j-x_i)\quad(j\ne i). \tag{4}
$$

These sets are open, bounded for fixed $t$, and have positive volume for each $n$ (use distinct points exactly on the graph). Write $Z_0(t)=1$ and

$$
c_d=\inf_{t>0}\overline C(Z(t)).
$$

This constant is finite by (3), and

$$
\underline C(Z(T))\ge c_d>0\quad\text{for every }T>0. \tag{5}
$$

To prove this fix $0<t<1/64$, $\beta=4\sqrt t$ and an integer $k\ge1$. Write $n=bk+r$, $0\le r<k$, and take $M=\lceil(n/k)^{1/m}\rceil$. Divide $Q$ into $M^m$ equal cubes and shrink each about its center to side $\ell=(1-\beta)/M$. Use $b$ specified cubes with $k$ points each and one more if $r>0$. At center $y$ use the affine map

$$
 (x,z)\longmapsto (y+\ell x,\ q(y)+\ell y\cdot x+\ell^2 z).
$$

It takes slopes to $y+\ell s$, has Jacobian $\ell^{m+2}$, and changes vertical and slope errors into at most $t\ell^2,t\ell$. For two images from different cubes their horizontal distance $D$ is at least $\beta/M\ge4\sqrt t\,\ell$. The vertical gap above the first point's plane is at least

$$
D^2/2-2t\ell^2-t\ell D>0.
$$

So arbitrary copies satisfy (4) together with tolerance $T$ for all large $n$. Disjoint horizontal cubes give

$$
Z_n(T)\ge \frac{n!}{(k!)^b r!}\ell^{(m+2)n}Z_k(t)^b Z_r(t).
$$

Taking normalized roots with $k,t$ fixed gives the lower bound

$$
(1-\beta)^{m+2}\frac{k}{e(k!)^{1/k}}\,k^a Z_k(t)^{1/k}.
$$

For $k=1$ this gives a strictly positive bound independent of $T$. Next send $k$ to infinity along a limsup subsequence, then $t\downarrow0$, to obtain (5). In particular no existence of a fixed-tolerance limit has been assumed.

## 2. Selecting quadratic patches

Fix full-dimensional $L$. Its boundary has a finite cover by local lower graphs $z=f(x)$ of convex Lipschitz functions in orthonormal coordinates. Each patch can be taken relatively compact in a larger chart with base in the interior of the projection of $L$, and all sufficiently short vertical intervals immediately above the graph in the patch lie in $L$. Indeed at a boundary point one may take the inward axis toward a fixed interior ball, and use the lower endpoint of the vertical fiber. The lower endpoint is convex on the projected body and locally Lipschitz in its interior; the upper endpoint is concave and strictly above it there.

By Alexandrov's theorem, for almost every base point $x_0$,

$$
f(x_0+h)=f(x_0)+b\cdot h+\tfrac12 h^\top Hh+o(|h|^2),\qquad H\ge0. \tag{6}
$$

The affine surface measure in this chart is $w(x)\,dx$, where $w=(\det H)^{1/(m+2)}$. Indeed generalized Gauss curvature equals $\det H/(1+|\nabla f|^2)^{(m+2)/2}$ and graph area has factor $\sqrt{1+|\nabla f|^2}$. These formulas at points of (6) follow from the tangent quadratic graph, since the second fundamental form is determined by the second-order expansion. The density is locally integrable: $w\le(\operatorname{tr}H/m)^p$, and the nonnegative coordinate second differences divided by the squared step have bounded integrals against a fixed smooth nonnegative cutoff supported in the chart (move the differences onto the cutoff). Apply Fatou to (6).

At $x_0$ and positive definite $B$, use the affine coordinates

$$
 x=x_0+rB^{-1/2}u,\qquad
 z=f(x_0)+b\cdot(x-x_0)+r^2v. \tag{7}
$$

Let $E=x_0+rB^{-1/2}Q$, let $F(u)$ denote the transformed graph function, and put $J=r^{m+2}(\det B)^{-1/2}$, the Jacobian. Then

$$
J^p=|E|_m(\det B)^{1/(m+2)}. \tag{8}
$$

* At a positive definite point choose $B=H$. Then $F\to q$ uniformly on $2\overline Q$ as $r\downarrow0$. All its subgradients $s$ at $u\in\overline Q$ satisfy $|s-u|\to0$ uniformly: use the two difference quotients at $u\pm he$ for unit $e$, $0<h<1/2$, bounding $|(s-u)\cdot e|$ by $h/2+2\|F-q\|_\infty/h$.
* At a singular point use $B=H+\tau I$, $\tau>0$. The limiting quadratic form has matrix $B^{-1/2}HB^{-1/2}$ between $0$ and $I$. Thus $F$ is bounded on $2\overline Q$ by a dimensional constant for small $r$. No asymptotic model for flat pieces is required.

Here is the finite selection used below. Given $\varepsilon>0$ and any prescribed positive accuracy in the first bullet, one can take finitely many patches such that their open graph pieces are disjoint, the residual compact subset of $\partial L$ has $\mathcal H^m$ measure $<\varepsilon$, and

$$
\left|\sum_{\rm positive}J^p-\Omega(L)\right|<\varepsilon,\qquad
\sum_{\rm singular}J^p<\varepsilon. \tag{9}
$$

One can require arbitrarily small patch diameters. Different chart groups can be confined to disjoint ambient open neighborhoods fixed before the choice of radii, with the selected centers in compact subsets of those neighborhoods.

Here are details. Partition the boundary measurably among the finitely many charts, lose a set of arbitrarily small graph area and affine measure, and take disjoint compact cores in the respective pieces, by regularity. Retain only points of (6) which are Lebesgue points of $w$ in their charts. Also require $\|H\|\le M$ and, at positive definite points, $\lambda_{\min}(H)\ge1/M$. This costs arbitrarily little in both measures by first taking $M$ large, then taking compact subsets. Use disjoint open neighborhoods of the cores inside the ambient chart neighborhoods. Take $\tau$ small: at singular centers $\det B\le \tau(M+\tau)^{m-1}$, and the sum of base volumes within each chart is bounded by the fixed chart size for disjoint patches.

Now all allowed base parallelepipeds have bounded eccentricity, with bound allowed to depend on $M,\tau$. At each retained center require the average of $w$ on the base to be within $\xi$ of $w(x_0)$, possible by differentiation and bounded eccentricity. Require also the bullet estimates, closure of the graph piece in its assigned neighborhood, and any needed smallness of the radius. These closed base parallelepipeds form a fine Vitali cover of the projected core. For clarity, one can choose disjoint members greedily, each of diameter at least half the supremum of remaining diameters, discarding intersecting members at each step. If infinite, their diameters tend to zero by bounded eccentricity and finite total volume. A missed point admits arbitrarily small members disjoint from the first $N$ choices. Each such member must eventually meet a later choice of at least half its diameter. Hence the missed points lie in a tail union of fixed dilates of the chosen sets, of volume tending to zero. A finite truncation thus misses arbitrarily little in both measures. Patch boundaries are null. The sum of averaging errors is at most $\xi$ times the sum of base volumes; at singular centers $w(x_0)=0$. This proves (9) by taking all losses sufficiently small.

For a **lower** bound one may instead select only positive definite centers, requiring just $\sum J^p>\Omega(L)-\varepsilon$. One may first exclude closed neighborhoods of any finite set of boundary points, at arbitrarily small affine cost, since affine measure has no atoms. In this variant it is not necessary to cover almost all graph area.

## 3. Upper bound near a prescribed hull

For $L\in\mathcal K(K)$ put $U_\rho(L)=\{P:d_H(P,L)<\rho\}$. We claim

$$
\inf_{\rho>0}\overline C\big(V(U_\rho(L))\big)\le c_d\,\Omega(L)^{1/p}. \tag{10}
$$

If $\dim L<d$, every sufficiently close hull lies in a fixed bounded box with at least one side $O(\rho)$, so the parallelepiped estimate proves (10).

Otherwise fix $t>0$. Select (9) making both errors for positive patches in §2 less than $t/3$. For each positive patch, a vertex on a sufficiently close hull whose point lies in an appropriate small ambient neighborhood of the graph over $E$, with base in $E$, satisfies in (7) the conditions of $Z(t)$, using its strict lower supports. We justify this transfer since it must hold for **all** the vertices involved, however numerous.

The compact graph over $\overline E$ has a neighborhood in which the only boundary of $L$ is the chosen lower graph. Every outward normal there on that graph has strictly negative last component: the fiber above has positive length and a horizontal normal is impossible in the interior of the base projection. For $P_j\to L$, $y_j\in\partial P_j$ tending to $y$, and unit outward normals $\nu_j\to\nu$, one has $y\in\partial L$ and $\nu$ outward at $y$, by passing to the limit in the support inequalities. This holds also after the fixed affine change of coordinates, renormalizing normals. In those coordinates an outward normal with negative last component is a positive multiple of $(s,-1)$, where $s$ belongs to the subdifferential of $F$. The two-sided difference-quotient estimate in §2 bounds **all** such $s$, not just a selected gradient. Thus on a thin open tube about this compact graph, restricted to base $E$ and with closure meeting $\partial L$ only on the graph over $\overline E$, all outward normals of sufficiently close hulls give lower slopes within $t$ of $u$; heights are within $t$ of $q(u)$. Otherwise a convergent subsequence contradicts the strict margins on $\overline E$. A vertex of a polytope has a strictly exposing normal, and that normal works against its entire subtuple. Consequently this class has upper constant at most $J\overline C(Z(t))$. For each singular patch the same height argument places the transformed points in a fixed dimensional box. All subtuples remain in convex position, so its upper constant is at most $D_d J$.

The open tubes cover the selected graph pieces. Their complement on $\partial L$ is compact of area less than $\varepsilon$. It has an open ambient neighborhood whose orthogonal projections onto each of the $d$ coordinate hyperplanes have volume less than $2\varepsilon$: the projections of the compact residual set have measure at most its area, and one may thicken it slightly. All boundary points of sufficiently close hulls lie in this neighborhood or the tubes, by the same normal compactness argument. Split the residual points by normal coordinate and sign as in (3), obtaining at most $2d$ classes with upper constants at most $D_K\varepsilon$, independent of the selection. Assign overlaps arbitrarily. In applying (3) we use only the supports inherited by the residual subtuple from the full hull: its own convex hull need not approximate $L$. By (2) and (9), for some $\rho>0$,

$$
\overline C(V(U_\rho(L)))^p
\le \overline C(Z(t))^p(\Omega(L)+\varepsilon)
     +D_d^p\varepsilon+2d(D_K\varepsilon)^p.
$$

First send $\varepsilon\downarrow0$, then $t\downarrow0$. This proves (10). A closed family $F$ is compact by Blaschke selection. Apply (10) at each of its members with a common additive tolerance, pass to a finite subcover, and use that a finite sum costs only the maximum at the normalized root scale. This proves the upper half of (1).

## 4. Lower bound: protecting the supporting planes

It suffices to realize the lower bound in every open neighborhood of any full-dimensional $L\subset K$ with $\Omega(L)>0$. We work **inside** $L$, including when $L$ touches $\partial K$.

First fix a Hausdorff tolerance $\rho>0$. Choose finitely many distinct exposed points $y_j$ of $L$ whose convex hull has Hausdorff distance $<\rho/2$ from $L$. For example, take a fine finite net of directions with unique support points, possible since the support function is Lipschitz and differentiable almost everywhere. The support functions agree at those directions and are uniformly Lipschitz on the sphere. Around the points take disjoint small closed neighborhoods of diameter $<\rho/2$ at total affine cost $<\varepsilon$. In each choose an open anchor ball in $\operatorname{int}L$, so close to $y_j$ that its points beat every point of $L$ outside the neighborhood in the direction exposing $y_j$. This uses the strict gap on a compact complement. One point in each ball guarantees the desired Hausdorff approximation for any hull contained in $L$.

Use the positive-only selection of §2 on the remaining boundary, taking the ambient neighborhoods of the compact chart cores disjoint from the anchor neighborhoods and from each other. Fix $0<\alpha<1$, put $s=1-\alpha$, and choose $0<\eta<1$ so small that

$$
 \alpha^2/8>(4+\sqrt m)\eta .
$$

Require $\sup_{\overline Q}|F-q|<\eta$ at every selected patch, and $\sum J^p>\Omega(L)-3\varepsilon$. In its normalized coordinates put an arbitrary configuration from $Z_k(\eta)$ through the map

$$
 (u,v)\mapsto (s u,\ s^2v+2\eta).
$$

Write $(u_i,v_i)$ for the resulting points and $b_i$ for their new supporting slopes. Then $u_i\in sQ$,

$$
\eta < v_i-q(u_i)<3\eta,\qquad |b_i-u_i|<\eta.
$$

They are strictly above $F$, and in $L$ because the physical vertical distance to the graph is $<4\eta r^2$ and the chart has available vertical room. Within the patch their planes are strictly supporting by construction. For $w\in\partial Q$,

$$
F(w)-\big(v_i+b_i\cdot(w-u_i)\big)
\ge \tfrac12|w-u_i|^2-4\eta-\eta|w-u_i|
\ge\alpha^2/8-(4+\sqrt m)\eta>0. \tag{11}
$$

This protects the plane against **every** point of $L$ outside the patch column. Indeed a point on or below the plane with projection outside $Q$ would give, by a segment from $(u_i,v_i)$ inside $L$, such a point at projection in $\partial Q$, contradicting (11). Moreover the part of $L$ on or below the plane inside the column has normalized height between $F(w)$ and the plane value, both bounded by a dimensional constant. In physical coordinates the whole cap therefore shrinks to the patch center as $r\downarrow0$. Require at selection that all these caps and the inserted points lie inside the ambient neighborhood of the chart core, possible before choosing the configurations by these uniform bounds. Within a chart group the base columns are disjoint. Across groups the neighborhoods are disjoint; the anchors also lie outside them. Consequently every inserted point is strictly exposed in the full union. Each anchor is strictly exposed as well.

The patch with Jacobian $J$ contributes a volume sequence $(Js^{m+2})^k Z_k(\eta)$ with lower constant at least $Js^{m+2} c_d$ by (5). The classes are disjoint. Use the lower allocation in (2) for the $n$ points less the fixed number of anchors; inserting finitely many specified labels in fixed positive-volume balls does not change the normalized root limit bound, since $n^{O(1)/n}\to1$. We obtain

$$
\underline C(V(U_\rho(L)))\ge c_d s^{m+2}\left(\sum J^p\right)^{1/p}.
$$

Send $\varepsilon\downarrow0$ and $\alpha\downarrow0$. This gives the lower half of (1). In particular (10) is equality, as the same lower bound holds for every $\rho>0$.

## 5. Consequences

Apply (1) to the entire space and divide by $|K|$ at the root scale. The supremum is positive by an inscribed ball and finite by the bounded-box estimate and the lower bound. Also $\Omega$ is upper semicontinuous: for $L_j\to L$, each fixed $U_\rho(L)$ eventually contains $L_j$. Apply the open lower bound there, then (10) as $\rho\downarrow0$. Compactness now gives attainment and the claimed large deviation and concentration statements by dividing by the total volume. No regularity of a maximizing body was needed.

One also obtains the higher-dimensional analogue of the expected count in Bárány's Theorem 3. Let $N_n$ count subsets of at least $d+1$ sample points in convex position. With $B=c_d A(K)^{1/p}/|K|$,

$$
\lim_{n\to\infty} n^{-p}\log\mathbb E N_n
=p^{-1}(B e^{-a})^p .
$$

Indeed $\mathbb E N_n=\sum_{k\ge d+1}\binom nk p(k,K)$. Above a fixed cutoff replace $p(k,K)$ from above by $((B+\delta)k^{-a})^k$, and use $\binom nk\le(en/k)^k$. The maximum log bound on the positive real line is $p^{-1}((B+\delta)e^{-a}n)^p$, attained at $k=((B+\delta)e^{-a}n)^p$. The sum and the finitely many smaller orders add only $O(\log n)$ on the log scale. For a lower bound take the nearest integer to the corresponding optimum with $B-\delta>0$ and use $\log\binom nk=k\log(en/k)+o(k)$ for $k\to\infty$, $k=o(n)$. Let $\delta\downarrow0$.

## References and scope

1. I. Bárány, [Sylvester's Question: The Probability That $n$ Points Are in Convex Position](https://doi.org/10.1214/aop/1022874826), *Annals of Probability* 27 (1999), 2020–2034. The target is (3.1), not the separate planar finite-$n$ inequalities below it.
2. I. Bárány, [A note on Sylvester's four-point problem](https://www.renyi.hu/~barany/cikkek/83.pdf), *Studia Scientiarum Mathematicarum Hungarica* 38 (2001), 73–77. The ambient entropy upper bound there motivates the small-projection variant (3).
3. E. M. Bronshtein, [$\varepsilon$-entropy of convex sets and functions](https://doi.org/10.1007/BF00967858), *Siberian Mathematical Journal* 17 (1976), 393–398.
4. R. Schneider, [Convex Bodies: The Brunn–Minkowski Theory](https://www.cambridge.org/core/books/convex-bodies-the-brunnminkowski-theory/400F6173EE613859F144E9598DDD8BDF), second edition, Cambridge University Press, 2014. Standard convex-geometric background, including Blaschke selection and almost-everywhere second-order regularity.

Two related results have different scopes. [Morin (2026)](https://doi.org/10.1017/jpr.2025.10066) gives finer asymptotics for **planar polygons**. [Marckert and Morin (2026)](https://doi.org/10.1214/26-EJP1563) study a companion problem in which a prescribed flat floor participates in the hull. Neither setting is the unrestricted fixed-$d$ convex-position limit (3.1) for $d\ge3$.

No finite search or numerical estimate is required.


## Review status

A separate internal read-through examined the replica argument, the uniform upper bound near a prescribed Hausdorff limit, and the supporting-plane separation in the lower bound. No claim of external certification or priority is made.
