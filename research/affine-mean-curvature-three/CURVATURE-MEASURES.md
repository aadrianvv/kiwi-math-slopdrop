# Curvature measure classes of arbitrary enclosed affine-area maximizers

Research draft. Proposed proof, pending independent review.

Let $P$ be a convex body in $\mathbb R^d$, $d=m+1\ge2$, and let
$$
 \Omega(P)=\int_{\partial P}\kappa_P^{\,q}\,d\mathcal H^m,\qquad q=\frac1{d+1},
$$
be its ordinary affine surface area, using generalized Gauss curvature.

**Theorem.** Suppose $\Omega(P)\ge\Omega(C)$ for every convex body $C\subseteq P$. Then:

* $\kappa_P>0$ at $\mathcal H^m$-almost every boundary point.
* In every lower graph chart the convex graph function has locally absolutely continuous Monge–Ampère measure with almost everywhere strictly positive density.
* The surface area measure $S_P$ and spherical area measure on $\mathbb S^m$ are mutually absolutely continuous.

In particular the conclusions hold for **every maximizer inside an arbitrary convex container**, with no regularity or symmetry hypothesis, since inward changes are then admissible. These are measure-class assertions, not classical regularity, positivity at every point, uniqueness, or elliptic type in [Schneider's sense](https://home.mathematik.uni-freiburg.de/rschnei/Aff.surf.ell.type.pdf#page=2).

The proof combines an inward graph perturbation near every extreme point, a null-set transport along affine faces, and a local application of the replacement argument of [Trudinger and Wang, *The affine Plateau problem*, Lemma 2.3](https://arxiv.org/pdf/math/0405541#page=9). The face transport is related to the stronger measure disintegration theorem of [Caravenna and Daneri, Theorem 3.3](https://cvgmt.sns.it/media/doc/paper/1434/disFacceConvCD.pdf); we give the needed weaker statement directly.

## 1. Graph neighborhoods of extreme points

Fix a unit direction $e$ and identify its perpendicular complement with $\mathbb R^m$. Write $D$ for the orthogonal projection of $P$ and its fibers as
$$
 P=\{(x,t):x\in D,\ g(x)\le t\le f(x)\},
$$
where $g$ is lower semicontinuous convex and $f$ upper semicontinuous concave. They are continuous and locally Lipschitz on $D^\circ$, where $g<f$. In the lower graph chart over $D^\circ$ affine area has integrand $(\det D^2g)^q\,dx$, with Alexandrov Hessian; similarly for $-f$ on the upper graph. Indeed at twice differentiability points
$$
 \kappa_P=\frac{\det D^2g}{(1+|\nabla g|^2)^{(d+1)/2}},
$$
and the slope factor cancels in the area integral. The part over $\partial D$ contributes zero: interiors of fiber segments have zero curvature where twice differentiable, and endpoints, including zero-length fibers, have zero $\mathcal H^m$ measure by Fubini on Lipschitz charts of $\partial D$ times the vertical coordinate. See also [Sheng, Trudinger and Wang, (1.1)–(1.2)](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=2).

Let $a=(x_0,g(x_0))$ be **extreme** in $P$, with $x_0\in D^\circ$. Then $a$ is outside the closed convex hull of the upper graph. Indeed the closure of that graph is a compact subset of $P$ missing $a$ by continuity at $x_0$ and $g(x_0)<f(x_0)$. Its convex hull is compact and cannot contain an extreme point other than one of its own generating points. This does **not** require $a$ to be exposed in $P$.

Strict separation therefore gives an affine function $\ell$ with $g(x_0)<\ell(x_0)$ and $\ell<f$ uniformly on $D$. The separating functional has nonzero vertical coefficient of the indicated sign by comparison with $(x_0,f(x_0))$. Adding a small positive multiple of $|x|^2$ gives a strictly convex quadratic $Q$ still strictly below $f$. The convex function $g_1=\max(g,Q)$ agrees with $Q$ on a neighborhood of $x_0$. Replacing the lower graph by $(1-s)g+s g_1$, $0<s<1$, gives an enclosed convex body with unchanged upper graph.

Everywhere in the lower graph integral we retain at least $(1-s)^{mq}$ times the old integrand, by positivity of the Hessians at almost every point. In the neighborhood where $g_1=Q$, on the set where $\det D^2g=0$ the new integrand is at least $s^{mq}(\det D^2Q)^q$. Since $mq<1$, a set of positive measure of this kind would give a strict improvement for small $s$, contradicting maximality.

Take a countable dense set of directions $e$. For any boundary point $a$ we can choose one with $a+\delta e\in\operatorname{int}P$ for some $\delta>0$, so $a$ is a lower graph point over $D^\circ$. Thus the preceding argument supplies a relatively open neighborhood $U$ of **all extreme points** in $\partial P$ where curvature is positive almost everywhere. Here use second countability to extract countably many of the neighborhoods just constructed, and transfer null sets by the locally Lipschitz graph charts.

## 2. An elementary compression lemma along affine faces

Let $D\subset\mathbb R^m$ be a convex body and let $g$ be finite, bounded, lower semicontinuous and convex on $D$. For $p\in\mathbb R^m$ put
$$
 C(p)=\operatorname*{argmax}_{y\in D}\{p\cdot y-g(y)\}.
$$
This is a nonempty compact convex set. For differentiability points $x\in D^\circ$ one has $x\in C(\nabla g(x))$, and $g$ is affine on this contact set. For fixed $b\in\mathbb R^m$ and $0<s<1$ define
$$
 T(x)=(1-s)x+s\,\operatorname{proj}_{C(\nabla g(x))}(b),
$$
where the projection is the Euclidean nearest point. Then
$$
 T_\#(\mathcal L^m|_{D^\circ})\ \le\ (1-s)^{-m}\mathcal L^m . \tag{1}
$$
Values at the null exceptional set are immaterial.

To prove this, first consider maps $(1-s)x+s\nabla\psi(\nabla u(x))$ on a convex open subset of $D^\circ$, with both functions smooth convex, $D^2u>0$, and $\psi$ defined on all $\mathbb R^m$. They are injective: dot the difference of values with the difference of the two gradients of $u$, using strict monotonicity for the first term and monotonicity for the second. Their Jacobian determinant is at least $(1-s)^m$ because $D^2\psi\,D^2u$ is similar to a positive semidefinite symmetric matrix. Change of variables proves (1) in this case. On each inner open homothet of $D^\circ$ about an interior point, approximate $g$ by smooth strictly convex functions by convolution and a vanishing positive quadratic. Their gradients converge wherever $g$ is differentiable. Passing to the limit against nonnegative continuous compactly supported tests and exhausting $D^\circ$ proves the same bound with $u=g$. The same limiting argument allows $\psi$ to be convex $C^1$ by convolution.

Now take
$$
 \psi_\epsilon(p)=\max_{y\in D}
       \left[p\cdot y-g(y)-\frac{\epsilon}{2}|y-b|^2\right].
$$
It is convex $C^1$ and its gradient is the unique maximizer: strict concavity gives uniqueness, compactness and upper semicontinuity give continuous dependence on $p$, and the two maximizing inequalities give the derivative. As $\epsilon\downarrow0$ the maximizer tends to the nearest point of $C(p)$ to $b$. Indeed any limit point maximizes the unpenalized functional, and the maximizing inequality against any $y\in C(p)$ gives distance to $b$ at most $|y-b|$. Passing to the limit proves (1), including measurability up to null sets.

## 3. Transporting the graph neighborhoods

We claim that almost every point of $\partial P$ is extreme. Fix one of the countably many graph directions from §1. In its lower graph, the set $Z$ of base points in $D^\circ$ lying under $U$ at which the graph fails to be twice differentiable with positive determinant is null. It may be replaced by a Borel null superset. For each $b\in\mathbb Q^m$ and $s\in\mathbb Q\cap(0,1)$, (1) shows that the preimage of $Z$ under $T$ is null. Discard the corresponding countable union of graph-null sets, also discarding nondifferentiability points in each chart.

Suppose a remaining boundary point $a$ is not extreme. Its normal $\nu$ is unique. Let $F$ be the exposed face for $\nu$, and take an extreme point $z$ of $F$, hence of $P$, distinct from $a$. Choose a direction $e$ in the countable family with $z+\delta e\in\operatorname{int}P$. This implies $\nu\cdot e<0$. Since $a$ has just this one normal, $a+\delta' e$ is interior for all sufficiently small $\delta'>0$: otherwise supporting or separating normals at a sequence of such points would limit to a normal at $a$ with nonnegative dot product with $e$. Thus both $a$ and $z$ are lower graph points of the **same** chart, with bases $x,y$ in $D^\circ$. The supporting plane shows $y\in C(\nabla g(x))$.

By choosing $b$ rational sufficiently close to $y$, its projection $y'$ to $C(\nabla g(x))$ is arbitrarily close to $y$ and different from $x$. Choose a rational $s<1$ sufficiently close to one. The point of the lower graph over $T(x)=(1-s)x+s y'$ then belongs to $U$ by continuity and $z\in U$. But it lies in the relative interior of a nontrivial boundary segment by affinity of $g$ on the contact set. At such a point no second-order expansion can have positive definite Hessian. Hence $T(x)\in Z$, a contradiction. This argument covers all face dimensions at once and does not presume an area disintegration with respect to normal classes.

By §1 the curvature is therefore positive at almost every boundary point. In particular $\det D^2g>0$ almost everywhere on every lower chart.

## 4. No singular Monge–Ampère part

We localize [Trudinger–Wang, Lemma 2.3](https://arxiv.org/pdf/math/0405541#page=9). For clarity, in the present setting their replacement moves the graph **inward** and leaves the projection fixed. Write $\mu_g(E)=|\partial g(E)|_m$ for the Aleksandrov Monge–Ampère measure of an interior Borel set in the lower chart; here $\partial g$ denotes the multivalued subgradient. We use the classical Aleksandrov facts used in that lemma: its absolutely continuous part is $(\det D^2g)\,dx$, and the convex Dirichlet problem on a ball with continuous boundary data and a finite nonnegative right-hand measure admits a convex solution continuous up to the boundary.

If $\mu_g$ has a nonzero singular part, differentiation of measures furnishes an arbitrarily small ball $B\Subset D^\circ$ with
$$
 \mu_g(B)>2\int_B\det D^2g\,dx+|B|_m .
$$
We may take the ball around an interior point of the singular measure and small enough that $\max_{\overline B}g<\min_{\overline B} f$ by continuity. Solve on $B$ for $v$ with boundary values $g$ and Monge–Ampère measure $(2\det D^2g+1)\,dx$. By convexity $v\le\max_{\partial B}g<f$ there. The set $\{v>g\}$ is nonempty: otherwise each slope supporting $g$ at an interior point of $B$ supports $v$ somewhere in $B$, by minimizing $v$ minus the corresponding affine function and using equality on the boundary. This would imply $\mu_v(B)\ge\mu_g(B)$, contrary to the choice of $B$.

Replace $g$ by $\max(g,v)$ on $B$, keeping $g$ elsewhere. The replacement is convex by the elementary pasting lemma: on each line inside the ball the maximum is convex; at entry its right slope is at least the original right slope, and at exit its left slope is at most the original left slope, since it agrees at the endpoints and dominates the original. It stays below $f$ and so defines an enclosed competitor. On the nonempty open set where $v>g$ the new graph integrand strictly increases almost everywhere. At points where the replacement equals $g$ and both have second-order expansions its Hessian dominates the old one by touching from above. Thus there is a strict gain in affine area, impossible. This proves $\mu_g\ll\mathcal L^m$ locally, and together with §3 gives equivalence of those measures on the open chart.

## 5. Transfer to the sphere

At any lower chart point over $D^\circ$ the **entire** set of outer unit normals consists of
$$
 N_e(p)=\frac{(p,-1)}{\sqrt{1+|p|^2}},\qquad p\in\partial g(x).
$$
Indeed the fiber rises into the interior, so all supporting normals have negative last component. The map $N_e$ is a smooth diffeomorphism onto the open lower hemisphere.

Any surface-null set on the boundary has a base-null projection in each chart. By §4 the union of subgradients over that base-null set is null in slope space, so the union of **all** corresponding normals is spherical-null. Conversely, at regular boundary points whose normal lies in a given spherical-null set, the subgradient is a singleton in a slope-null set in each lower chart. Their base sets have zero Monge–Ampère measure and hence are Lebesgue-null by §3. The locally Lipschitz charts then give surface-null sets.

Use the countable chart cover of §1. The last implication gives $S_P\ll\sigma$ for spherical area $\sigma$. If $S_P(E)=0$ for a Borel set $E$, the regular points with normal in $E$ are surface-null, as are all nonregular points. Their full normal image is spherical-null by the first implication, and contains $E$ because every unit direction has a supporting point. Hence $\sigma\ll S_P$ as well.
