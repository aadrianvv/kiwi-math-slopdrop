# Affine-area asymptotics for convex lattice polytopes

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r279.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

## 1. Statements

Fix $d\ge2$ and abbreviate
$$
m=d-1,\qquad p=\frac{d-1}{d+1},\qquad \nu=dp.
$$
Write $B$ for the Euclidean unit ball and $\sigma_d=\mathcal H^{d-1}(\partial B)$. Let $\Omega$ be the ordinary affine surface area
$$
\Omega(L)=\int_{\partial L}\kappa_L(x)^{1/(d+1)}\,d\mathcal H^{d-1}(x)
$$
of a convex body, with generalized Gauss curvature, and set it to zero on compact convex sets of dimension less than $d$. For a compact convex body $K$ with nonempty interior put
$$
A(K)=\sup\{\Omega(L):L\subseteq K,\ L\text{ compact convex}\}.
$$

Let $\Lambda$ be any **fixed** unimodular lattice in $\mathbb R^d$, and let $G_R=R^{-1}(\Lambda+\xi_R)$ for $R>0$, with arbitrary shifts $\xi_R$. Let $\mathcal P_R(K)$ denote the full-dimensional convex polytopes in $K$ whose vertices belong to $G_R$, and $f_0(P)$ the number of vertices. Logs are natural.

Here $A(K)$ is the previously studied $IS_1(K)$; see [Giladi, Huang, Schütt and Werner, Lemma 3.2(i)](https://arxiv.org/pdf/1908.07897#page=7) for attainment. The question here is its role in the lattice asymptotics, not the introduction or existence of that extremum.

**Theorem 1.** There are finite strictly positive constants $b_d,c_d$ depending only on dimension such that
$$
\boxed{\displaystyle
\lim_{R\to\infty}\frac{\max_{P\in\mathcal P_R(K)}f_0(P)}{R^\nu}=b_d A(K),
\qquad
\lim_{R\to\infty}\frac{\log|\mathcal P_R(K)|}{R^\nu}=c_d A(K).}
\tag{1}
$$
The optimizers of $\Omega$ exist. All vertex-maximizing polytopes approach the set of optimizers, and the fraction of all polytopes outside any fixed neighborhood of this set is at most $\exp(-cR^\nu)$ for some $c>0$ and all sufficiently large $R$. In particular there is a limit shape whenever the optimizer is unique, including every ellipsoid.

More precisely, for a family $\mathcal D$ of nonempty compact convex subsets of $K$, let $T_R(\mathcal D)$ denote either the maximum vertex number or the log count restricted to $\mathcal P_R(K)\cap\mathcal D$, with value $0$ for an empty family. Let $\tau_d$ stand for $b_d$ or $c_d$ respectively. Then
$$
\begin{aligned}
\limsup_{R\to\infty}R^{-\nu}T_R(F)&\le\tau_d\sup_{L\in F}\Omega(L) &&(F\ \text{closed}),\\
\liminf_{R\to\infty}R^{-\nu}T_R(O)&\ge\tau_d\sup_{L\in O}\Omega(L) &&(O\ \text{open}),
\end{aligned}\tag{2}
$$
in the Hausdorff topology, with empty supremum taken as zero.

**Theorem 2.** Let $S_d(n)$ be the minimum Euclidean surface area of a full-dimensional convex lattice polytope in $\mathbb R^d$ with exactly $n$ vertices in $\mathbb Z^d$. Then
$$
\boxed{\displaystyle
\lim_{n\to\infty}n^{-(d+1)/d} S_d(n)
=\sigma_d(b_d\sigma_d)^{-(d+1)/d}.}
\tag{3}
$$
After translation and scaling by $n^{-1/\nu}$, every asymptotically minimizing sequence converges to the ball of radius $(b_d\sigma_d)^{-1/\nu}$.

Equation (3) addresses the surface-area question in [Bárány, *Extremal problems for convex lattice polytopes: a survey* (2008), §4, manuscript p. 5, the second item labeled Open problem 2](https://www.renyi.hu/~barany/cikkek/psurveyAMS.pdf#page=5). It specifies the constant by a local variational formula, not a closed numerical evaluation. The volume-minimization question of §3 is different. Equation (1) refines the order of magnitude of [Bárány, *Random points, convex bodies, lattices*, Theorem 2.2](https://arxiv.org/abs/math/0304462). For [Bárány, Bureaux and Lund, Question 1](https://arxiv.org/pdf/1610.06400#page=17), the result gives concentration on the entire variational maximizing set; it does **not** assert uniqueness for every $K$. The planar limit-shape phenomenon and the corresponding planar constants are classical. Neither (1) nor (3) concerns the count of equivalence classes of unrestricted shape at given volume.

The main issue is not a summation over boundary patches. It is that, when normalized about different points of a paraboloid, a lattice changes shape. A single optimal finite configuration need not replicate. We transfer a *mean of finite-template values over the space of unimodular lattices*, using equidistribution twice and making no continuity assumption on a limiting local entropy.

## 2. Crude counting and small projections

For a finite set of available points, a configuration means an unordered subset, with no repetitions. We use $T$ for either maximum cardinality or log count of the eligible subsets. Local classes include the empty set and are hereditary, and all their members are in convex position, meaning that every point is a vertex of the convex hull. If each global configuration can be split point by point into finitely many local classes, then $T$ is bounded above by the sum of their values. In the counting case each tuple of local subsets has at most one union. Conversely, if arbitrary choices from disjoint regions can be joined, the lower bound is the sum. A finite union of alternatives costs at most the maximum plus the log of the number of alternatives.

**Box bound.** For any bounded full-dimensional parallelepiped $W$ of volume $V$, in coordinates where the available affine lattice has covolume one, assume that its lattice points affinely span the space. Both values of $T$ for all configurations in convex position in $W$ are at most
$$
C_d V^p. \tag{4}
$$
Indeed, the number of lattice points is $O_d(V)$: triangulate their hull using all points as vertices; each simplex has volume at least $1/d!$. By [Bárány and Vershik, Theorem 1 and its corollary](https://www.renyi.hu/~barany/cikkek/52.pdf#page=1), the number of equivalence classes of full-dimensional lattice polytopes of volume at most $V$ is at most $\exp(C_dV^p)$, and each has $O_d(V^p)$ vertices (the vertex bound is due to Andrews). For the first assertion one can sum the fixed-volume bound over multiples of $1/d!$. Each class has at most $O_d(V)^{d+1}$ placements by choosing images of an affine basis of vertices. Every lower-dimensional configuration can be completed using points of $W$ outside its affine span, one by one to full dimension; adjoining such points keeps every former vertex. Thus they too are covered by subsets of the full-dimensional vertex sets, proving (4) with a changed constant. For a fixed box and mesh $R^{-1}$, the spanning hypothesis holds for all large $R$, uniformly over shifts and lattice shapes in a compact part of the lattice space. This follows by bounded covering radii on compact sets. In these coordinates the bound is $C_d R^\nu |W|^p$.

**Small projections near a fixed graph.** Let $f$ be a convex Lipschitz function on a bounded open convex chart in $\mathbb R^m$. Take a compact base set $E$ in a relatively compact subchart, with $|E|_m<\epsilon$. For all sufficiently thin neighborhoods of the graph over $E$, the configurations in convex position there have
$$
\limsup_{R\to\infty} R^{-\nu} T\le C\epsilon^{1-p}, \tag{5}
$$
with $C$ depending on the chart and its Lipschitz bound, and the neighborhood allowed to depend on $E,\epsilon$.

Here are details. Cover $E$ by cubes of a grid of small **fixed** side $h$, retaining all closed cubes meeting $E$. Their total base volume is at most $2\epsilon$ once $h$ is sufficiently small. In each cube centered at $z$ choose a supporting affine function $\ell_z$ of $f$ at $z$. With $\mu=\Delta f$ the nonnegative distributional Laplacian on the base, we have
$$
0\le \sup_{\text{cube}}(f-\ell_z)\le C_m h^{2-m}\mu(B(z,C_m h)).
\tag{6}
$$
To verify this let $g=f-\ell_z$. It is convex, nonnegative and vanishes at $z$. On every ray the radial derivative at distance $r$ is at least $g(z+r\omega)/r$ wherever it exists. For almost every such $r$, the flux of $\nabla g$ through that sphere equals $\mu(B(z,r))$ by the divergence formula (equivalently, test the distributional identity against radial cutoffs). Thus the spherical mean of $g$ is at most $C_m r^{2-m}\mu(B(z,r))$. The ball mean is no larger by radial monotonicity. For $r$ between $2\sqrt m h$ and $3\sqrt m h$, the average over the ball about any cube point of radius $r/2$ bounds $g$ there by convexity, and the ball is inside $B(z,r)$. This proves (6), also for $m=1$ using the two-point sphere.

Use parallelepipeds over the doubled cubes, with vertical displacement from $\ell_z$ bounded by $C_m h^{2-m}\mu(B(z,C_m h))+h^2$, enlarging $C_m$ for the doubled cubes. Their interiors cover the compact graph. Write $a_z=1+h^{-m}\mu(B(z,C_m h))$. The volumes satisfy $|W_z|\le C_m h^{m+2}a_z$ and, by bounded overlap and local finiteness of $\mu$, $\sum_z h^m a_z\le C$. Applying (4) and Hölder yields
$$
\sum_z |W_z|^p \le C\sum_z h^m a_z^p\le C\epsilon^{1-p}.
$$
The boxes are finite and fixed before passing to the mesh limit. This proves (5).

## 3. Paraboloid blocks and the lattice dynamics

Use the notation
$$
Q=(-1/2,1/2)^m,\qquad q(x)=|x|^2/2.
$$
For $t>0$, a configuration of points $(x_i,z_i)$ belongs to $\mathcal C(t)$ if $x_i\in Q$, $|z_i-q(x_i)|<t$, and there exist slopes $s_i$ such that
$$
|s_i-x_i|<t,\qquad z_j>z_i+s_i\cdot(x_j-x_i)\quad (j\ne i).
\tag{7}
$$
Let $T_R(t;\Lambda,\xi)$ be either local statistic on the available lattice $R^{-1}(\Lambda+\xi)$ for this class. Define
$$
\tau_d=\inf_{t>0}\ \limsup_{R\to\infty}\ \sup_{\xi}
        R^{-\nu}T_R(t;\mathbb Z^d,\xi).
\tag{8}
$$
Dependence on the choice of statistic is understood; (4) gives finiteness.

**Block lemma.** For every fixed unimodular lattice $\Lambda$,
$$
\inf_{t>0}\limsup_{R\to\infty}\sup_\xi R^{-\nu}T_R(t;\Lambda,\xi)
=\inf_{t>0}\liminf_{R\to\infty}\inf_\xi R^{-\nu}T_R(t;\Lambda,\xi)
=\tau_d>0.
\tag{9}
$$

To see the dynamics, at center $y$ and side scale $\ell$ use the affine map
$$
A_{\ell,y}(x,z)=(y+\ell x,\ q(y)+\ell y\cdot x+\ell^2z).
$$
It has determinant $\ell^{m+2}$, so pulling back the available lattice gives an affine lattice of mesh parameter $r=R\ell^{(m+2)/d}$ and unimodular shape
$$
\Lambda_{\ell,y}
=\operatorname{diag}(\ell^{1/d} I_m,\ell^{-m/d})
\begin{pmatrix} I_m&0\\-y^\top&1\end{pmatrix}\Lambda.
\tag{10}
$$
In particular $r^\nu=R^\nu\ell^m$. For a bounded box $D\subset\mathbb R^m$ and any continuity set $U$ for the invariant probability $\eta$ on $X=SL_d(\mathbb R)/SL_d(\mathbb Z)$,
$$
\int_D {\bf1}\{\Lambda_{\ell,y}\in U\}\,dy\longrightarrow |D|_m\,\eta(U)
\quad(\ell\downarrow0).
\tag{11}
$$
This is the standard expanding horosphere equidistribution theorem; see [Kleinbock and Margulis, §1, especially (1.1)–(1.3)](https://arxiv.org/pdf/math/0702433#page=1). Move the last coordinate to the first, take their block dimensions $1,m$ and time $(m/d)\log(1/\ell)$, and use normalized Lebesgue measure on $D$ in the expanding parameter. A signed coordinate permutation may be used. The result also holds for boxes differing from $D$ by volume $o(1)$.

Fix small $0<t<1/100$ and $\epsilon>0$. Choose finitely many disjoint Borel continuity sets $U_1,\ldots,U_k$ in $X$, with compact closures and total $\eta$-measure $>1-\epsilon$. Choose them so small that two shapes in one cell are related by a linear map $B$ with determinant one arbitrarily close to the identity, with the necessary closeness specified below. Indeed the quotient has local sections; cover a compact core by small continuity balls and subtract previous balls in order. Write $p_i=\eta(U_i)$ and
$$
M_i(r)=r^{-\nu}\sup_{\Lambda'\in U_i,\xi}T_r(t;\Lambda',\xi).
$$
Discard empty cells. For $r$ large all $M_i(r)$ are bounded by a common dimensional constant by (4). The suprema are realized since the possible values form a finite list for fixed $r$.

A template attaining $M_i(r)$ in its chosen lattice and phase can be transferred to **every** shape in $U_i$ with **every** phase at the same $r$. In the log-count case transfer the whole family by one affine map. Apply $B$ as above to take one linear lattice to the other, followed by a translation of size $O(1/r)$ to align affine shifts, possible by bounded covering radii. By choosing the cells small depending on $t$, and then $r$ large, the image of each configuration satisfies (7) with tolerance $2t$ and base $(1+t)Q$. Indeed the transformed lower normals are $B^{-\top}(s_i,-1)$ renormalized to last entry $-1$; this is a uniform small perturbation on bounded slopes. The base and height perturbations are uniform as well, and strict support is preserved exactly by the affine map. No separation estimate for the original lattice points is needed.

### Upper subdivision

Take any fixed starting lattice $\Lambda_1$. For a small fixed $0<\delta<1$ put $r=R\delta^{(m+2)/d}$. A configuration in $\mathcal C(t\delta^2/2)$ splits over the grid of cubes of side $\delta$ with arbitrary translation. Grid boundaries can be avoided for almost every translation. A subtuple in a cube centered at $y$, pulled back by $A_{\delta,y}$, belongs to $\mathcal C(t)$, since the slope and height errors scale by $\delta^{-1}$ and $\delta^{-2}$ respectively. If the normalized shape lies in $U_i$, its contribution is at most $r^\nu M_i(r)$. Otherwise it is at most $C_dr^\nu$ by (4) applied to a fixed enclosing box: for fixed $\delta$, the shapes in (10) as $y$ ranges over the bounded region have compact closure, even those outside the chosen cells. The required threshold on $R$ can depend on $\delta$.

Average these upper bounds over the grid translation uniformly modulo $\delta\mathbb Z^m$. For a sum over grid centers the mean is $\delta^{-m}$ times the integral over the allowed centers, here $(1+\delta)Q$. Since $r^\nu=R^\nu\delta^m$, (11) gives, by choosing $\delta$ sufficiently small and then all sufficiently large $R$,
$$
R^{-\nu}\sup_{\xi} T_R(t\delta^2/2;\Lambda_1,\xi)
\le \sum_{i=1}^k p_i M_i(r)+C_d'\epsilon.
\tag{12}
$$
There is no uniform equidistribution claim about changing test functions here. Only the finitely many fixed cells are tested, and their coefficients are bounded; the sum of the finitely many weight errors can be required smaller than $\epsilon$.

### Lower replication

Now fix **any sufficiently large $r$**, without a limit in $r$, and any fixed output lattice $\Lambda_2$. For the output mesh $R^{-1}$ put $\ell=(r/R)^{d/(m+2)}$ and use a translated grid of centers with spacing $(1+10\sqrt t)\ell$, retaining the centers in $(1-(1+t)\ell)Q$. For a center with $\Lambda_{\ell,y}\in U_i$, transfer its template as above into the pulled-back lattice, then apply $A_{\ell,y}$. Use the empty set at other centers. The resulting points have horizontal coordinates in $Q$, height errors at most $2t\ell^2$ and slope errors at most $2t\ell$. The base distance $D$ between points in distinct used blocks is at least $(10\sqrt t-t)\ell$. The gap over the first point's plane is at least
$$
D^2/2-4t\ell^2-2t\ell D>0.
$$
Consequently arbitrary choices can be united in $\mathcal C(T)$ for any prescribed $T>0$ and all sufficiently large $R$. The regions are disjoint, so the count multiplies, or cardinalities add. The conclusion works for every output shift.

Average the lower bounds over the grid translation as before, now using (11) with $\ell\downarrow0$. This gives
$$
\liminf_{R\to\infty}R^{-\nu}\inf_\xi T_R(T;\Lambda_2,\xi)
\ge(1+10\sqrt t)^{-m}\sum_i p_i M_i(r).
\tag{13}
$$
The shift need not equidistribute. It was handled by the affine transfer, and the averaged bound depends only on shapes.

Let $U(\Lambda_1)$ denote the first infimum in (9) for the starting lattice. For fixed $t,\epsilon,\delta$ as in (12), the limsup on the left of (12) is at least $U(\Lambda_1)$. Choose one large $R$ so the corresponding $r$ is above all transfer thresholds and the sum on the right is at least $U(\Lambda_1)-(C_d'+1)\epsilon$. Apply (13) with that single fixed $r$. Sending $\epsilon\downarrow0$ and then $t\downarrow0$ proves that the second infimum in (9) for $\Lambda_2$ dominates the first for $\Lambda_1$. Since the reverse inequality is automatic for identical input and output lattices, (9) follows for all fixed shapes. Strict positivity follows already from (13) by using cells of positive total mass and fixed $r$ large: a single point on the paraboloid can be realized by a choice of shift, contributing at least one vertex or $\log 2$ including the empty choice.

**Uniformity on compact sets.** For any compact $C\subset X$ and $\epsilon>0$ there is $T>0$ such that
$$
\limsup_{R\to\infty}\ \sup_{\Lambda\in C,\xi}R^{-\nu}T_R(T;\Lambda,\xi)
\le \tau_d+\epsilon .
\tag{9a}
$$
In (11) convergence is uniform on compact sets of starting lattices by [Kleinbock and Margulis, Theorem 1.2](https://arxiv.org/pdf/math/0702433#page=2), first for continuous compactly supported tests and then by approximation for the relatively compact continuity cells used here. The complement is handled by subtraction from total mass. Hence (12) is uniform for $\Lambda_1\in C$ with one $\delta$, since for fixed $\delta$ all the normalized shapes involved stay in a compact set. By (13) and (9), $\sum p_iM_i(r)\le (1+10\sqrt t)^m\tau_d$ for every sufficiently large $r$. Choose $t$ small, the error allowance in (12) small, and finally $\delta$ as there, and use $T=t\delta^2/2$. This proves (9a). No uniform assertion over all of $X$ is needed.

## 4. Selecting quadratic patches

Fix full-dimensional $L$. Its boundary has a finite cover by local lower graphs $z=f(x)$ of convex Lipschitz functions in orthonormal coordinates. Each patch can be taken relatively compact in a larger chart with base in the interior of the projection of $L$, and all sufficiently short vertical intervals immediately above the graph in the patch lie in $L$. Indeed at a boundary point one may take the inward axis toward a fixed interior ball, and use the lower endpoint of the vertical fiber. The lower endpoint is convex on the projected body and locally Lipschitz in its interior; the upper endpoint is concave and strictly above it there.

By Alexandrov's theorem, for almost every base point $x_0$,

$$
f(x_0+h)=f(x_0)+b\cdot h+\tfrac12 h^\top Hh+o(|h|^2),\qquad H\ge0. \tag{14}
$$

The affine surface measure in this chart is $w(x)\,dx$, where $w=(\det H)^{1/(m+2)}$. Indeed generalized Gauss curvature equals $\det H/(1+|\nabla f|^2)^{(m+2)/2}$ and graph area has factor $\sqrt{1+|\nabla f|^2}$. These formulas at points of (14) follow from the tangent quadratic graph, since the second fundamental form is determined by the second-order expansion. The density is locally integrable: $w\le(\operatorname{tr}H/m)^p$, and the nonnegative coordinate second differences divided by the squared step have bounded integrals against a fixed smooth nonnegative cutoff supported in the chart (move the differences onto the cutoff). Apply Fatou to (14).

At $x_0$ and positive definite $D$, use the affine coordinates

$$
 x=x_0+rD^{-1/2}u,\qquad
 z=f(x_0)+b\cdot(x-x_0)+r^2v. \tag{15}
$$

Let $E=x_0+rD^{-1/2}Q$, let $F(u)$ denote the transformed graph function, and put $J=r^{m+2}(\det D)^{-1/2}$, the Jacobian. Then

$$
J^p=|E|_m(\det D)^{1/(m+2)}. \tag{16}
$$

* At a positive definite point choose $D=H$. Then $F\to q$ uniformly on $2\overline Q$ as $r\downarrow0$. All its subgradients $s$ at $u\in\overline Q$ satisfy $|s-u|\to0$ uniformly: use the two difference quotients at $u\pm he$ for unit $e$, $0<h<1/2$, bounding $|(s-u)\cdot e|$ by $h/2+2\|F-q\|_\infty/h$.
* At a singular point use $D=H+\tau I$, $\tau>0$. The limiting quadratic form has matrix $D^{-1/2}HD^{-1/2}$ between $0$ and $I$. Thus $F$ is bounded on $2\overline Q$ by a dimensional constant for small $r$. No asymptotic model for flat pieces is required.

Here is the finite selection used below. Given $\varepsilon>0$ and any prescribed positive accuracy in the first bullet, one can take finitely many patches such that their open graph pieces are disjoint, the residual compact subset of $\partial L$ has $\mathcal H^m$ measure $<\varepsilon$, and

$$
\left|\sum_{\rm positive}J^p-\Omega(L)\right|<\varepsilon,\qquad
\sum_{\rm singular}J^p<\varepsilon. \tag{17}
$$

One can require arbitrarily small patch diameters. Different chart groups can be confined to disjoint ambient open neighborhoods fixed before the choice of radii, with the selected centers in compact subsets of those neighborhoods.

Here are details. Partition the boundary measurably among the finitely many charts, lose a set of arbitrarily small graph area and affine measure, and take disjoint compact cores in the respective pieces, by regularity. Retain only points of (14) which are Lebesgue points of $w$ in their charts. Also require $\|H\|\le M$ and, at positive definite points, $\lambda_{\min}(H)\ge1/M$. This costs arbitrarily little in both measures by first taking $M$ large, then taking compact subsets. Use disjoint open neighborhoods of the cores inside the ambient chart neighborhoods. Take $\tau$ small: at singular centers $\det D\le \tau(M+\tau)^{m-1}$, and the sum of base volumes within each chart is bounded by the fixed chart size for disjoint patches.

Now all allowed base parallelepipeds have bounded eccentricity, with bound allowed to depend on $M,\tau$. At each retained center require the average of $w$ on the base to be within $\xi$ of $w(x_0)$, possible by differentiation and bounded eccentricity. Require also the bullet estimates, closure of the graph piece in its assigned neighborhood, and any needed smallness of the radius. These closed base parallelepipeds form a fine Vitali cover of the projected core. For clarity, one can choose disjoint members greedily, each of diameter at least half the supremum of remaining diameters, discarding intersecting members at each step. If infinite, their diameters tend to zero by bounded eccentricity and finite total volume. A missed point admits arbitrarily small members disjoint from the first $N$ choices. Each such member must eventually meet a later choice of at least half its diameter. Hence the missed points lie in a tail union of fixed dilates of the chosen sets, of volume tending to zero. A finite truncation thus misses arbitrarily little in both measures. Patch boundaries are null. The sum of averaging errors is at most $\xi$ times the sum of base volumes; at singular centers $w(x_0)=0$. This proves (17) by taking all losses sufficiently small.

For a **lower** bound one may instead select only positive definite centers, requiring just $\sum J^p>\Omega(L)-\varepsilon$. One may first exclude closed neighborhoods of any finite set of boundary points, at arbitrarily small affine cost, since affine measure has no atoms. In this variant it is not necessary to cover almost all graph area.

**A recurrence condition for the upper estimate.** At positive definite centers we may additionally require that the normalized lattice obtained by pulling the original lattice back through (15) have shape in one fixed compact subset of $X$. This subset can depend on $L,\varepsilon,\Lambda$ and the chart cover, but **not** on the subsequent accuracy required of the quadratic approximation. This point is essential when using (9a).

In chart coordinates denote the original unimodular lattice by $\Lambda'$. Ignoring translation, the normalized shape after (15) is
$$
(\det D)^{-1/(2d)}\operatorname{diag}(D^{1/2},1)
\operatorname{diag}(r^{1/d}I_m,r^{-m/d})
\begin{pmatrix}I_m&0\\-b^\top&1\end{pmatrix}\Lambda'.
$$
The first factor with its scalar ranges in a compact subset of $SL_d$ under our bounds on $D=H$. For almost every $b$ in any fixed bounded box the remaining shape belongs to some compact set infinitely often as $r=1/j\to0$. Indeed exhaust $X$ by increasing compact continuity sets $C_k$ with $\eta(C_k)\to1$. By (11) the proportion of slopes eventually avoiding $C_k$ is at most $1-\eta(C_k)$, using Fatou on the indicators of its complement. Intersect these exceptional sets over $k$.

Null sets of slopes pull back to null sets of positive definite base points. At each such point $x$, expansion (14) gives $f(y)-f(x)-\nabla f(x)\cdot(y-x)\ge c_x|y-x|^2$ for all nearby $y$. Convexity at differentiability points $y$ therefore gives $|\nabla f(y)-\nabla f(x)|\ge c_x|y-x|$. Partition into countably many sets with a common lower bound for $c_x$, a common valid distance and diameter smaller than that distance. On each gradient image the inverse is Lipschitz, proving the assertion. Thus one may first discard an arbitrarily small set in both measures to fix a common $C_k$ in all charts, then take compact cores as above. At each retained positive center the recurrent radii still give a fine Vitali cover for arbitrarily stringent approximation tolerances. The finite selection and (17) are unchanged.

## 5. Upper bound near a prescribed body

Let $U_\rho(L)$ be the open Hausdorff ball of radius $\rho$ about $L$. We claim
$$
\inf_{\rho>0}\ \limsup_{R\to\infty}R^{-\nu}T_R(U_\rho(L))
\le\tau_d\Omega(L).
\tag{18}
$$
For lower-dimensional $L$, nearby hulls lie in a fixed bounded box with at least one side $O(\rho)$, so (4) suffices. For full-dimensional $L$, fix $\varepsilon>0$ and the compact range of the preceding recurrence condition, then use (9a) with error $\varepsilon$ to obtain a tolerance $t$.

Select (17) making both errors for positive patches in §4 less than $t/3$. For each positive patch, a vertex on a sufficiently close hull whose point lies in an appropriate small ambient neighborhood of the graph over $E$, with base in $E$, satisfies in (15) the conditions of $\mathcal C(t)$, using its strict lower supports. We justify this transfer since it must hold for **all** the vertices involved, however numerous.

The compact graph over $\overline E$ has a neighborhood in which the only boundary of $L$ is the chosen lower graph. Every outward normal there on that graph has strictly negative last component: the fiber above has positive length and a horizontal normal is impossible in the interior of the base projection. For $P_j\to L$, $y_j\in\partial P_j$ tending to $y$, and unit outward normals $\nu_j\to\nu$, one has $y\in\partial L$ and $\nu$ outward at $y$, by passing to the limit in the support inequalities. This holds also after the fixed affine change of coordinates, renormalizing normals. In those coordinates an outward normal with negative last component is a positive multiple of $(s,-1)$, where $s$ belongs to the subdifferential of $F$. The two-sided difference-quotient estimate in §4 bounds **all** such $s$, not just a selected gradient. Thus on a thin open tube about this compact graph, restricted to base $E$ and with closure meeting $\partial L$ only on the graph over $\overline E$, all outward normals of sufficiently close hulls give lower slopes within $t$ of $u$; heights are within $t$ of $q(u)$. Otherwise a convergent subsequence contradicts the strict margins on $\overline E$. A vertex of a polytope has a strictly exposing normal, and that normal works against its entire subtuple. The lattice pulled back by (15) has mesh parameter $R J^{1/d}$ and normalized shape in the chosen compact set. Thus the normalized upper contribution of this patch is at most $J^p(\tau_d+\varepsilon)$ by (9a). For a singular patch (15) puts the points in a fixed dimensional box, giving upper contribution at most $C_d J^p$ by (4).

The complement of the open tubes on $\partial L$ is compact of area $<\varepsilon$. Cover it by finitely many compact parts of the original chart cover (fixed slightly smaller closed charts covering the boundary suffice). Each part has base projection of measure $<\varepsilon$. Apply (5) in each of these charts. The resulting open sets, together with the tubes, contain all vertices of all sufficiently close hulls by the same normal compactness argument. Splitting every configuration among the pieces and using (17) bounds the left side of (18) by
$$
(\tau_d+\varepsilon)(\Omega(L)+\varepsilon)+C_d\varepsilon+C_L\varepsilon^{1-p}.
$$
Let $\varepsilon\downarrow0$. The finite-subcover argument on any closed $F$ now proves the upper half of (2) by Blaschke compactness.

## 6. Lower bound: preserving supporting planes

It suffices to work inside a prescribed full-dimensional $L\subseteq K$ with $\Omega(L)>0$, in any given neighborhood.

First fix a Hausdorff tolerance $\rho>0$. Choose finitely many distinct exposed points $y_j$ of $L$ whose convex hull has Hausdorff distance $<\rho/2$ from $L$. For example, take a fine finite net of directions with unique support points, possible since the support function is Lipschitz and differentiable almost everywhere. The support functions agree at those directions and are uniformly Lipschitz on the sphere. Around the points take disjoint small closed neighborhoods of diameter $<\rho/2$ at total affine cost $<\varepsilon$. In each choose an open anchor ball in $\operatorname{int}L$, so close to $y_j$ that its points beat every point of $L$ outside the neighborhood in the direction exposing $y_j$. This uses the strict gap on a compact complement. One point in each ball guarantees the desired Hausdorff approximation for any hull contained in $L$. Take the approximation sufficiently fine to guarantee full dimension, and fix one available lattice point in each anchor ball for every sufficiently large $R$.

Use the positive-only selection of §4 on the remaining boundary, taking the ambient neighborhoods of the compact chart cores disjoint from the anchor neighborhoods and from each other. Fix $0<\alpha<1$, put $s=1-\alpha$, and choose $0<\eta<1$ so small that

$$
 \alpha^2/8>(4+\sqrt m)\eta .
$$

Require $\sup_{\overline Q}|F-q|<\eta$ at every selected patch, and $\sum J^p>\Omega(L)-3\varepsilon$. In its normalized coordinates put an arbitrary configuration from $\mathcal C(\eta)$ through the map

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
\ge\alpha^2/8-(4+\sqrt m)\eta>0. \tag{19}
$$

This protects the plane against **every** point of $L$ outside the patch column. Indeed a point on or below the plane with projection outside $Q$ would give, by a segment from $(u_i,v_i)$ inside $L$, such a point at projection in $\partial Q$, contradicting (19). Moreover the part of $L$ on or below the plane inside the column has normalized height between $F(w)$ and the plane value, both bounded by a dimensional constant. In physical coordinates the whole cap therefore shrinks to the patch center as $r\downarrow0$. Require at selection that all these caps and the inserted points lie inside the ambient neighborhood of the chart core, possible before choosing the configurations by these uniform bounds. Within a chart group the base columns are disjoint. Across groups the neighborhoods are disjoint; the anchors also lie outside them. Consequently every inserted point is strictly exposed in the full union. Each anchor is strictly exposed as well.

The full map from the template to the physical patch has Jacobian $Js^{m+2}$. Its pullback of $G_R$ has mesh parameter $R(Js^{m+2})^{1/d}$ and a fixed unimodular shape with potentially changing phase. Use (9) with tolerance $\eta$ on each of the finitely many patches. Their regions are disjoint, and the anchors are fixed, so the normalized lower contribution is at least
$$
\tau_d s^m\sum J^p\ge \tau_d s^m(\Omega(L)-3\varepsilon).
$$
Send $\varepsilon$ and then $\alpha$ to zero. This proves the lower half of (2).

Theorem 1 is stated for full-dimensional polytopes. If one counts lower-dimensional hulls too, they have log count $o(R^\nu)$: the lower-dimensional box argument at the start of §5 applies equally to all configurations by (4), and the family of lower-dimensional convex subsets of the fixed $K$ is compact, so one can take a finite subcover. This inclusion does not change the count limit or concentration.

The supremum $A(K)$ is finite and positive by the affine isoperimetric inequality and an interior ball. Applying (2) to the entire space proves (1). For existence of an optimizer, take a converging subsequence of vertex-maximizing hulls and apply (18) at its limit. More generally (18) and the open lower estimate imply upper semicontinuity of $\Omega$ on the space: a fixed nearby full-dimensional body with positive affine area gives its own lower bound inside the neighborhood in (18). Thus closed sets missing the maximizers have a strict gap, giving both concentration claims by (2). For an ellipsoid the affine isoperimetric inequality and strict volume monotonicity on proper convex subsets give uniqueness.

## 7. Minimal surface area

Use the usual affine and Euclidean isoperimetric inequalities, with $S(L)$ denoting Euclidean surface area:
$$
\Omega(L)\le\sigma_d\left(\frac{|L|}{|B|}\right)^p
\le \sigma_d\left(\frac{S(L)}{\sigma_d}\right)^{d/(d+1)}.
\tag{20}
$$
Equality throughout forces a ball. Put $R_n=n^{1/\nu}$ and $r_*=(b_d\sigma_d)^{-1/\nu}$. For any $r>r_*$, (1) on $rB$ gives for all sufficiently large $n$ a full-dimensional lattice polytope in $R_n rB$ with more than $n$ vertices. Retain exactly $n$ vertices including an affine basis. All remain extreme. By monotonicity of surface area, this yields
$$
\limsup_n R_n^{-m} S_d(n)\le\sigma_d r_*^m.
$$

Conversely let $P_n$ have exactly $n$ vertices and $S(P_n)\le C R_n^m$. Andrews' vertex bound gives $|R_n^{-1}P_n|\ge c>0$. Together with bounded surface area this gives a uniform diameter bound after scaling. Indeed, the John ellipsoid has volume bounded below by the dimension-dependent inclusion and has bounded surface area by monotonicity. The product of its largest $d-1$ semiaxes is bounded above by the projection area formula, so the smallest is bounded below and all are bounded above. This also shows existence of the minimum for each fixed $n\ge d+1$ by integer translation and finiteness (examples exist by taking distinct integer parameters on the moment curve).

Translate the scaled bodies to a fixed bounded box. Any Hausdorff subsequential limit $L$ has nonempty interior by volume continuity. By (18) for maximum cardinality, allowing the corresponding lattice shifts,
$$
1\le b_d\Omega(L).
$$
Equation (20) and continuity of surface area give $S(L)\ge\sigma_d r_*^m$. This proves (3) since $m/\nu=(d+1)/d$. In case of asymptotic equality every limit is a ball of radius $r_*$; centering by the centroid gives convergence of the entire sequence.

## Sources and scope

* I. Bárány and A. M. Vershik, [On the number of convex lattice polytopes](https://www.renyi.hu/~barany/cikkek/52.pdf), *Geometric and Functional Analysis* **2** (1992), 381–393. The count used in (4) requires only their upper bound up to constants.
* D. Kleinbock and G. Margulis, [On effective equidistribution of expanding translates of certain orbits in the space of lattices](https://arxiv.org/abs/math/0702433), §1. Only qualitative convergence on compact families is needed.
* O. Giladi, H. Huang, C. Schütt and E. M. Werner, [Constrained convex bodies with extremal affine surface areas](https://arxiv.org/abs/1908.07897), *Journal of Functional Analysis* **279** (2020), 108531. Their inner affine surface area at parameter one is the functional $A$ used above.
* R. Schneider, [Convex Bodies: The Brunn–Minkowski Theory](https://www.cambridge.org/core/books/convex-bodies-the-brunnminkowski-theory/400F6173EE613859F144E9598DDD8BDF), second edition, 2014, for standard convex-geometric background.
* I. Bárány, [The limit shape of convex lattice polygons](https://www.renyi.hu/~barany/cikkek/63.pdf), *Discrete & Computational Geometry* **13** (1995), 279–295, and [Random points, convex bodies, lattices](https://arxiv.org/abs/math/0304462), §§2–3. The planar theory precedes the present argument.
* I. Bárány, J. Bureaux and B. Lund, [Convex cones, integral zonotopes, limit shape](https://arxiv.org/abs/1610.06400), Question 1. Question 2 there concerns a different, zonotopal ensemble.

The constants in (8) are lattice constants. No identification with constants for independent random points or a closed form in dimensions $d\ge3$ is claimed.
