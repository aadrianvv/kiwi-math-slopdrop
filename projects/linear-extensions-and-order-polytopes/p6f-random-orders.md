# Typical linear extension counts of random multidimensional orders

For fixed $d\ge2$ let $P_n$ be the coordinatewise partial order on $n$ independent uniform points of $[0,1]^d$, equivalently the intersection of $d$ independent uniform total orders. Write $e(P_n)$ for its number of linear extensions.

**Proposed theorem.** There is $0<C_d<\infty$ such that
$$
 \frac{e(P_n)^{1/n}}{n^{1-1/d}}\longrightarrow C_d
$$
almost surely. Also $n^{-1}\mathbf E\log e(P_n)-(1-1/d)\log n\to\log C_d$.

[Brightwell (1992)](https://doi.org/10.1007/BF00420352) bounds this ratio between positive constants with high probability and proves concentration of $\log e(P_n)$. Here we obtain convergence. See the [historical notes](supporting/extensions/typical-notes.md) for the distinction from the related mean-count problem and the limits of the priority check. We study the logarithm of the count for the sampled order. Taking expectation before the logarithm gives a different problem, equivalent to enumerating antichains in one higher dimension.

## 1. Volumes, insertion and filling

For a fixed configuration $X$ of $m$ points let $V(X)$ be the volume of assignments $y_x\in[0,1]$ satisfying $y_x\le y_{x'}$ whenever $x\le x'$ coordinatewise. We ignore ties among points. By sorting the labels, $V(X)=e(P(X))/m!$. More generally $V_{L,U}(X)$ restricts the labels instead to $[L(x),U(x)]$ where both endpoints are coordinatewise nondecreasing and $h\le U-L\le H$ for some fixed $0<h\le H$. These intervals may be outside $[0,1]$.

Adding a point to a configuration of $m$ points multiplies this last volume by a factor between $c h/(m+1)$ and $H$ for an absolute $c>0$. For the lower bound first give the new point a feasible label. The largest of its lower endpoint and all predecessor labels works by monotonicity of the bounds. Contract all labels toward their own interval midpoints by a fraction $\epsilon=1/(m+2)$. This preserves order. Now shift the old strict predecessors down by $\epsilon h/4$, all other old points up by that amount, and let the new label vary by up to that amount in either direction. Everything stays feasible since the predecessor set is an ideal. The transformation on the old variables is a fixed injection of determinant $(1-\epsilon)^m$, giving the bound by Fubini. In particular replacing one point changes log volume by $O(1+\log((m+1)H/h))$.

We also need a way to fill many missing points without losing a full $\log m$ per point. For $X\subset[0,1]^d$ of size $m$ put
$$
 R_x=\min\big(1,\min_{x'\in X\setminus\{x\}}\|x-x'\|_1\big).
$$
For any subset $Y\subseteq X$ and $0<\epsilon<1$,
$$
 V(X)\ge (1+(d+1)\epsilon)^{-m}V(Y)\prod_{x\in X\setminus Y}(\epsilon R_x/2).             \tag{1}
$$
Extend any labeling of $Y$ monotonically to $X$ by the maximum label below each point, using zero if none. Add $\epsilon\sum_i x_i$ at every point. Distinct comparable points now have a gap at least $\epsilon$ times their distance. Allow each new label an independent upward variation of length $\epsilon R_x/2$ and divide all labels by $1+(d+1)\epsilon$. The old labels can be recovered, proving (1).

For $m$ independent uniform points, conditionally on one point at any position, the probability of $R_x<m^{-1/d}e^{-s}$ is at most $C_d' e^{-ds}$ for $s\ge0$ by a union bound. Hence in expected log volume each missing point in a deterministic omitted region contributes at least $-(\log m)/d+\log(\epsilon/2)-O_d(1)$ apart from the global factor in (1).

For use on a bad region we record a complementary upper bound. If $X$ consists of $m$ uniform independent points in a measurable subset of volume $u>0$ of the unit cube, then
$$
 \mathbf E\log V(X)\le -\tfrac m d\log m+m(C+\log(1/u)).                   \tag{2}
$$
Indeed by Jensen it suffices to bound the mean volume. Enlarging the domain of the position integral to the full cube costs a factor $u^{-m}$. With the last coordinate $1-y$, the $m$ points of the position-label integral form an antichain in $[0,1]^{d+1}$ almost everywhere. Orthogonal projection to the hyperplane perpendicular to the all-ones vector is bi-Lipschitz on this set with a uniform constant, since no difference direction is close to either unit diagonal. Thus the last component along the diagonal is a Lipschitz function of the projection. Extend it to a fixed box in the hyperplane, preserving the Lipschitz constant. Record its values rounded to mesh $m^{-1/d}$ on a grid of comparable mesh in this box. The first value costs polynomially many choices and each successive value along a spanning tree costs only a bounded number. There are $e^{O(m)}$ records, each confining the diagonal component of each point to length $O(m^{-1/d})$ given its projection. Integration gives (2). We use $0\log0=0$ throughout.

Let $X_n$ denote the random point set and write
$$
 B_n=n^{-1}\mathbf E\log V(X_n)+\tfrac1d\log n.
$$
This is bounded above and below by (2) and (1) with $Y$ empty. By the insertion bound and bounded differences, $n^{-1}(\log V(X_n)-\mathbf E\log V(X_n))\to0$ almost surely. We prove that $B_n$ converges.

## 2. A deterministic macroscopic profile

Pass to a sequence realizing $B=\limsup B_n$. For a mesh $1/q$ on the cube, extend every admissible labeling to a monotone function as in (1). Round its grid values down to multiples of $1/q$. On each mesh box all labels lie between the recorded value at the lower corner and $1/q$ plus that at the upper corner. These piecewise constant endpoints $L,U$ are monotone, of width between $1/q$ and $2$. Use a consistent convention for shared faces.

There are at most $D_q=(q+1)^{(q+1)^d}$ records. For each fixed record the log volume satisfies a bounded differences estimate with single point bound $O(\log(nq))$ by insertion. Hence the expectation of the maximum log volume over valid records is at most the maximum of the expectations plus $O(\sqrt{n\log D_q}\log(nq))$ by the usual exponential moment bound. Since the union covers all admissible labelings, taking for example $q=\lceil\log n\rceil$ yields a deterministic record with
$$
 \mathbf E\log V_{L_n,U_n}(X_n)\ge \mathbf E\log V(X_n)-o(n).             \tag{3}
$$

Pass to a subsequence so that $L_n$ converges on all interior rational points, and let $f$ be the supremum of these limiting values strictly below the argument in all coordinates, or zero for an empty set. This function is monotone and valued in $[0,1]$. At every interior continuity point of $f$, both endpoints converge to $f$, by bracketing between fixed rational points. Indeed a given upper endpoint is below the lower endpoint at any fixed strictly larger rational point plus $1/q$ for all large $n$.

We detail the regularity used here. Every bounded coordinatewise nondecreasing function is differentiable almost everywhere in the open cube. One proof uses the completed graph of the function extended by clamping input coordinates to $[0,1]$. Include all heights between the limits from strictly below and strictly above, and negate the height coordinate. No two graph points are strictly ordered in all $d+1$ coordinates. As in (2), this graph is Lipschitz over the diagonal hyperplane, and projects onto that entire hyperplane since every parallel diagonal line crosses the completed graph. By Rademacher its parametrization is differentiable almost everywhere. The images of exceptional points in the first $d$ coordinates are null, as are images where projection of the derivative to those coordinates is singular, by the Lipschitz area formula. Off these images, each vertical fiber is a singleton, since a vertical segment would give a kernel direction at an interior point of the segment. By continuity there and invertibility of the projected derivative, solving its first-order expansion gives differentiability of the original function.

Fix $0<\delta,\eta<1$. Subdivide the cube into equal boxes of side $\rho$ sufficiently small. There are good boxes covering volume at least $1-\eta$, each with a coordinatewise nondecreasing affine function $A_Q$ satisfying
$$
 \sup_Q|f-A_Q|\le\delta\rho,\qquad
 [L_n(x),U_n(x)]\subset [A_Q(x)-\delta\rho,A_Q(x)+\delta\rho]\quad (x\in Q)              \tag{4}
$$
for all large $n$ in the subsequence. Indeed choose a large compact set of interior differentiability points with common radius for an arbitrarily small fixed tolerance in the differentiability estimate and uniformly bounded derivatives. Such a set is obtained by increasing the bound and shrinking the radius, followed by inner regularity. At each box meeting the set take a tangent there. The approximation holds also on a small enlargement of the box with smaller tolerance. Bracket every point of the box between nearby continuity points strictly smaller and larger in all coordinates, close enough that the tangent varies by less than $\delta\rho/4$. Finitely many such brackets suffice by compactness, giving (4).

Write $V_Q$ for volume with the affine interval in (4) and $u$ for the volume of the remaining region $W$. Choose $m$ arbitrarily large along the subsequence. The function $L_m$ is nonnegative, $U_m\le1+1/q$, so the contribution on $W$ can be bounded using (2) after a rescaling. Ignoring comparisons across boxes, (3) gives
$$
 \frac1m\sum_{Q\ {\rm good}}\mathbf E\log V_Q(X_m\cap Q)
    +(1-u)\frac{\log m}d\ \ge\ B-O_d(u(1+\log(1/u)))-o_m(1).             \tag{5}
$$
Indeed conditional on its count $j$ the points in $W$ are uniform there, and $\mathbf E[j\log j]\ge mu\log(mu)$. The error is zero for $u=0$ apart from $o_m(1)$.

## 3. Replication and filling

Fix a small $\epsilon>0$ and $0<\sigma<1/2$. Choose $\delta$ in (4) sufficiently small compared with $\epsilon\sigma$. Take $m$ fixed as in (5), and then any large $N$. Put $h=(1-\sigma)^2$,
$$
 k=\left\lfloor h(N/m)^{1/d}\right\rfloor,\qquad \lambda=h/k.
$$
In each good parent $Q$ shrink about its center by $1-\sigma$, subdivide into $k^d$ equal cubes and shrink each about its own center by $1-\sigma$. The resulting daughter cubes $Q'$ have side $\lambda\rho$. For a point $x'$ of $X_N$ in a daughter, let $x$ be its inverse image under the translation and dilation from $Q$ to $Q'$. Transfer a feasible parent labeling by
$$
 y'=A_Q(x')+\lambda(y-A_Q(x)).
$$
Within a daughter this is an affine rescaling of all heights with the same additive constant. Consequently it preserves order and multiplies volume by $\lambda$ per point.

For points in different daughters of the same parent that are comparable, order can fail by at most $2\lambda\delta\rho$ by monotonicity of $A_Q$. Their distance is at least $\sigma(1-\sigma)\rho/k$. For points from different parents (4) bounds the possible error by $4\delta\rho$ relative to monotonicity of $f$, and their distance is at least $\sigma\rho$. Adding $\epsilon\sum_i x'_i$ restores order. Adding a further $2\delta$ and dividing by $1+4\delta+d\epsilon$ gives all labels in $[0,1]$. Apply (1) to fill the missing points. The covered volume is $v=(1-u)h^d$.

Let $H_Q(j)$ in the next calculation denote the expected log volume $\log V_Q$ for $j$ independent uniform points in $Q$, writing $H_Q(0)=0$. A daughter contains $J_N\sim\operatorname{Bin}(N,\lambda^d\rho^d)$ points. Given its size the inverse images are independent uniform points in $Q$. For fixed $m$,
$$
 \limsup_{N\to\infty}
 \left|\mathbf E H_Q(J_N)-\mathbf E\log V_Q(X_m\cap Q)\right|
    =O_{\delta,\rho}(\sqrt m\log(m+2)).
$$
Indeed $N\lambda^d\to m$. Couple the two counts independently. Their mean-square difference is $O(m)$ in the limit, and by insertion the absolute change per point is $O_{\delta,\rho}(1+\log(1+J_N+|X_m\cap Q|))$, whose second moment is $O_{\delta,\rho}(\log^2(m+2))$, for instance by concavity of $\log^2(e+x)$.

Taking expected logarithms, dividing by $N$ and adding $(\log N)/d$, the missing points from (1) cost at most $(1-v)(C+|\log\epsilon|)$ after normalization. The two global rescalings cost $O_d(\epsilon+\delta)$. The remaining lower bound is
$$
 \frac{k^d}N \sum_{Q\ {\rm good}}\mathbf E H_Q(J_N)
   +v\left(\log\lambda+\tfrac1d\log N\right).
$$
As $N\to\infty$ this is at least $h^d$ times the left side of (5), up to an error tending to zero as $m\to\infty$ for the fixed subdivision. Thus
$$
 \liminf B_N\ge h^d \left[B-O_d(\eta(1+\log(1/\eta)))\right]
      -O_d\big(\epsilon+\delta+(1-v)(1+|\log\epsilon|)\big).
$$
Take $\sigma,\eta$ arbitrarily small for fixed $\epsilon$, with $\delta$ small as required, then send $\epsilon$ to zero. This proves convergence. Stirling's formula gives $C_d=\exp(B-1)$. $\square$
