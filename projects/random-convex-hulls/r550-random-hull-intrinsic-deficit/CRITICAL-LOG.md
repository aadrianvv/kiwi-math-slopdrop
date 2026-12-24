# Exact fast variance on the first high-index line

This is an application of the body constructed in [SECOND-LOG](SECOND-LOG.md), the cap formula of [VARIANCE-FAST](VARIANCE-FAST.md) and the lower bound of [FULL-LOG](FULL-LOG.md).

## 1. Result

Let $k\ge1$, $d=2k+2$, $j=k+2$, so $2j=d+2$. For a single fixed $B\subset K\subset2B$,
$$
        \frac{\operatorname{Var} V_j(P_n)}{V_j(K)^2}
                    \asymp_{d,b} n^{-1-2/d}\log n .
$$
Here $P_n$ is the hull either of $n$ iid samples from $\nu$ or of a Poisson process of intensity $n\nu$, with $b^{-1}\mu\le\nu\le b\mu$ for the uniform probability $\mu$ on $K$, and the intrinsic volumes of the empty hull are zero. The infimum over the same sandwich has this order; the lower bound holds uniformly at any fixed bounded eccentricity with corresponding constants. This is variance only. It includes $d=4,j=3$ but not $d=3,j=2$, which is in the low-index range already covered by the ball.

The lower bound is [FULL-LOG, (1)](FULL-LOG.md). We prove the upper bound for the body $K_*$ of [SECOND-LOG](SECOND-LOG.md) before its final dilation, so $B/2\subset K_*\subset B$. Relative variances are unchanged by the dilation. Put $t=1/n$, $\gamma=(d-2)/d$.

## 2. Cap geometry at the last relevant generation

Take a maximal family of uniform mass-$t$ caps with disjoint John cores as in [VARIANCE-FAST, §2](VARIANCE-FAST.md). Use its formula (4) and notation: for each cap $C$ of normal $u$, height $H$ and base John semiaxes $w_1\le\cdots\le w_{d-1}$, put
$$
          r=\operatorname{diam}C\asymp w_{d-1},\qquad
          q(C)= t H^k/\big(\prod_{l=1}^k w_l\big)^2 .
$$
We have $w_1\gtrsim H$, $t\asymp H\prod_l w_l$ and $ct\le H\le C_d t^{1/d}$. It suffices to prove
$$
                         \sum_C q(C)^2\lesssim_d t^{1+2/d}\log n .
 \tag{1}
$$

Use the open regions and parent supports of SECOND-LOG, with its fixed $\eta,\epsilon$. For the given $u$ follow the nested regions containing it, and stop at the **last** such region $U$, of parent radius $\rho$, for which
$$
                   H\le \rho L^2,\qquad L=\eta\delta_U(u) .
 \tag{2}
$$
The root qualifies for all large $n$, and the radii decrease geometrically. We have
$$
                                  r\lesssim \rho L .
 \tag{3}
$$
In fact in $U$ the limiting support $h_*$ is at most the parent ball support $h_U$, and $(h_U-h_*)(u)\lesssim\rho L^2$ by SECOND-LOG (7). For each unit $e\perp u$, the direction of $u\pm Le$ belongs to $U$. At any $y\in C$ we have
$$
      (u\pm Le)\cdot y\le h_U(u\pm Le),\qquad
          u\cdot y\ge h_U(u)-O(\rho L^2).
$$
Subtracting gives $|e\cdot(y-p_U(u))|\lesssim\rho L$ with $p_U(u)$ the parent support point, since $\sqrt{1+L^2}-1\lesssim L^2$. This proves (3).

We will use the following elementary observation. Suppose a ball inside $K_*$ of radius $R$ has support deficit $D$ at $u$, the difference of its support and that of $K_*$ taken positive. Interpolating it toward a support point of $K_*$ at $u$ with fraction $\tau=\min(1,H/(2D))$ on the ball (one when $D=0$) gives an interior ball of radius $\tau R$ with deficit at most $H/2$. Hence
$$
                              w_1^2\gtrsim H\tau R .
 \tag{4}
$$
If $H\le\tau R$ use the disk cut from this ball by the cap base and John containment. Otherwise use $w_1\gtrsim H$.

### Case A: a plane is active at $u$ in the replacement on $U$

Write $p$ for its fixed support point. It is retained in $K_*$ by SECOND-LOG §3. At a tie use $v=u$ and $\theta=0$. Otherwise let $v$ be a nearest boundary point of the set of strict activity of that plane within $U$ and $\theta=|u-v|$. In both cases
$$
                       \theta\lesssim L,\qquad v\in U .
$$
Indeed every direction $x$ of activity of the plane associated to center $s$ satisfies $|s-x|\le3\eta\delta_U(x)$ by SECOND-LOG §2.1. Thus the active locus lies in a ball of radius $4\eta\delta_U(s)$ about $s$, compactly within $U$. Its boundary is a tie by local finiteness. At $v$ another active generator is a ball, since two active planes were excluded there. Its retained tangent ball has radius $\epsilon\rho/2$ at a point $p'$ with $|p'-p|\lesssim \rho L$, by the tie geometry. Its deficit at $u$ is at most $(p-p')\cdot(u-v)\lesssim \rho L\theta$.

If $\theta>0$, the whole open angular ball of radius $\theta$ around $u$ supports $p$, giving $r\lesssim H/\theta$ by testing the directions of $u\pm(\theta/2)e$ for $e\perp u$. Consequently the fraction $\tau$ of (4) is at least $c r/(\rho L)$ by (3), also when $\theta=0$. We have shown
$$
                w_1^2\gtrsim Hr/L,\qquad
                t\gtrsim H r (Hr/L)^k,\qquad
                q(C)^2\lesssim t^2(L/r)^{d-2}.
 \tag{5}
$$
The whole cap lies within $r$ of $p$.

### Case B: no plane is active at $u$ in this replacement

At a tie choose any active ball and $v=u$. Otherwise $u$ lies in the open region $V$ of a unique child ball. Take $v$ nearest on its boundary. The ball's active locus stays within $O(L)$ of $u$ compactly in $U$: use the bounds $|x-c|\le8\eta\delta_U(x)$ and $|x-s'|\le16\eta\delta_U(x)$ for its associated pair center $s'$ in SECOND-LOG §2.1. In particular $v$ is a tie within $U$, and $\delta_U(v)\asymp\delta_U(u)$. We have
$$
                          \rho |u-v|^2\lesssim H,
$$
because otherwise the child would have qualified in (2); explicitly $\epsilon\rho\eta^2\delta_V(u)^2<H$ and the boundary distance here is less than one. This bound holds also at a tie.

Write $p'$ for the child support point at $v$. The retained tangent ball of radius $\epsilon\rho/2$ there has deficit $O(H)$ at $u$: the limit support at $u$ is at most that of the active child of radius $\epsilon\rho$, and the two balls' supports at $u$ differ by $(\epsilon\rho/2)(1-u\cdot v)$. Thus by (4)
$$
                w_1^2\gtrsim \rho H,\qquad
                t\gtrsim H r(\rho H)^k,\qquad
                q(C)^2\lesssim t^2\rho^{-(d-2)} .
 \tag{6}
$$
The whole cap is within $O(r)$ of $p'$. Indeed the retained ball's support point at $u$ is within $O(\sqrt{\rho H})=O(r)$ of $p'$ and belongs to a constant height enlargement of $C$, of diameter $O(r)$ by homothety.

## 3. Counting the disjoint cores

Assign each cap in either case to a small chart of the replacement on $U$ containing its tie direction $v$. The chart has center $s$ and scale $L_s=\eta\delta_U(s)\asymp L$. Use $L_s$ for $L$ up to factors in the rest of the count. The bounded list of SECOND-LOG §2.1 supplies only boundedly many possible points $p$ for Case A. In Case B the possible $p'$ lie in a bounded union of portions of $(d-2)$-spheres of diameter scale $O(\rho L_s)$: the tie locus lies in an affine hyperplane section of the unit sphere in the chart, and a ball support point is its center plus $\epsilon\rho v$. As in SECOND-LOG §2.2 these portions have radius-$r$ covering number $O((\rho L_s/r)^{d-2})$ for $r\lesssim\rho L_s$, with uniform constants even at small or degenerate equality spheres.

Use dyadic diameter bins, writing $r$ also for the lower endpoint of a bin. The following elementary boundary-layer count will be used in each ball of radius $C r$. Every point of a cap of height at most $H'$ has distance at most $H'$ from the boundary of $K_*$. The volume of these points within the ball is $O(H' r^{d-1})$. Indeed intersect $K_*$ with the ball; distance to the complement can only decrease. Its inner boundary layer has this volume bound by coarea for the distance function (gradient of norm one almost everywhere inside), since all inner parallel sets are convex and have boundary areas bounded by that of the ball by surface-area monotonicity. For $H'\ge r$ use the volume of the ball. Divide by the lower bound $ct$ for a core volume to bound the number in the bin.

In Case A, (5) gives $H\lesssim H'=t^{2/d} L_s^\gamma/r$. The sum of squared weights for this chart and bin is at most
$$
       C\frac{H' r^{d-1}}t\,t^2(L_s/r)^{d-2}
                             = C t^{1+2/d} L_s^{d-2+\gamma} .
$$
There are $O(\log n)$ bins by $r\gtrsim H\gtrsim t$.

In Case B, (6) gives $H\lesssim H'=t^{2/d}r^{-2/d}\rho^{-\gamma}$. The analogous sum is at most
$$
    C(\rho L_s/r)^{d-2}\frac{H' r^{d-1}}{t}\, t^2\rho^{-(d-2)}
                = C t^{1+2/d} L_s^{d-2}(r/\rho)^\gamma .
$$
By (3) the geometric sum over $r$ is $O(t^{1+2/d}L_s^{d-2+\gamma})$. Finally $d-2+\gamma=d-1-2/d$ is exactly the exponent summed over every chart and generation in SECOND-LOG (1), (6). This gives (1) above and finishes the proof. $\square$
