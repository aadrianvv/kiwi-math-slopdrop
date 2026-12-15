# The wet-part variance conjecture for random polytopes in arbitrary convex bodies

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r191.md)

Proposed proof. The review is a mathematical reading, not peer review or formal verification.

## Statement

Let $d\ge2$ be fixed and $K\subset\mathbb R^d$ a convex body (a compact convex set with nonempty interior) of volume one. A cap is the intersection of $K$ with a closed halfspace. Write
$$
 v(x)=\min_{C\ni x}|C|,\qquad W(t)=\{x\in K:v(x)\le t\},\qquad w(t)=|W(t)|,
$$
where $x\in K$, the minimum is over caps and $|\cdot|$ denotes volume. Let $K_n$ be the convex hull of $n$ independent uniform points of $K$, and $\Pi_n$ the analogous hull of a Poisson sample of mean $n$. Write $f_i$ for the number of $i$-faces. For the Poisson model use ambient volume and the usual face counts on lower-dimensional hulls, with zero for the empty hull.

**Theorem.** For $P=K_n$ or $\Pi_n$ and all sufficiently large $n$,
$$
 \boxed{\qquad
 \operatorname{Var}|P|\asymp_d n^{-1}w(1/n),\qquad
 \operatorname{Var}f_i(P)\asymp_d n\,w(1/n)\quad(0\le i\le d-1).
 \qquad}
 \tag{1}
$$
The constants and threshold for $n$ depend only on $d$, not on $K$.

## Prior work and what is new

[Bárány and Reitzner, *On the variance of random polytopes*, Adv. Math. 225 (2010), p. 1988, immediately after (1.1)](https://www.renyi.hu/~barany/cikkek/121.pdf#page=3) conjectured both orders in (1) for the binomial model. Their Theorems 1.3 and 2.1 already supply the lower bounds for the binomial and Poisson models. They prove upper bounds for polytopal containers with dependence on the number of flags. The comparisons in (1) concern each coordinate individually, not an asymptotic constant or a covariance matrix.

The planar case is known: see [Bárány–Steiger, Theorem 1.2](https://people.cs.rutgers.edu/~steiger/comgeo1160-1.pdf#page=3) and [Pardon, Theorem 1.2](https://arxiv.org/pdf/1003.4209#page=2). For smooth bodies see the discussion of Reitzner's work on [p. 1987 of Bárány–Reitzner](https://www.renyi.hu/~barany/cikkek/121.pdf#page=2) and the sharper face-count asymptotics of [Calka–Yukich, Theorems 1.1–1.2](https://arxiv.org/pdf/1206.4975#page=2).

We prove the matching upper bounds for arbitrary convex bodies, uniformly in the body, including in dimensions $d\ge3$. The main step is a uniform $L^2$ estimate for the operator of sharing a small cap. It follows from Plancherel on the imaginary axis and positivity at a real parameter. This bounds the second moment of the number of visible facets in the Efron–Stein approach of Bárány–Reitzner. It bypasses their [separate two-scale conjecture about intersections of covering caps](https://www.renyi.hu/~barany/cikkek/121.pdf#page=13); we do not claim that conjecture.

Below $\lesssim_d$ denotes an upper bound up to a dimension-only factor; $\asymp_d$ means this in both directions. We will use the classical wet-part scale comparison of Bárány–Larman (see [Bárány, *Random points and lattice points in convex bodies*, Corollary 7.3](https://www.renyi.hu/~barany/cikkek/rsurv.pdf#page=9)):
$$
 w(\lambda s)\lesssim_d \lambda^d w(s)\qquad
 (\lambda\ge1,\ 0<s\le s_0(d)).
 \tag{2}
$$

## 1. A weighted Laplace transform

Write $h(\xi)=\sup_{x\in K}\langle x,\xi\rangle$ and define
$$
 Lf(\xi)=\int_K e^{\langle x,\xi\rangle-h(\xi)} f(x)\,dx.
$$
We have
$$
 \|Lf\|_{L^2(\mathbb R^d)}\le(2\pi)^{d/2}\|f\|_{L^2(K)}.
 \tag{3}
$$

Indeed take $f\in L^2(K)$ and compactly supported $g\in L^2(\mathbb R^d)$. For complex $\zeta$ set
$$
 F(\zeta)=\int_{\mathbb R^d}\int_K
 e^{\zeta(\langle x,\xi\rangle-h(\xi))}
 f(x)\overline{g(\xi)}\,dx\,d\xi .
$$
This is entire by boundedness of the exponent's coefficient on the integration supports, and $|F(\zeta)|\le\|f\|_1\|g\|_1$ on the closed right half-plane. For real $u\ne0$, the multiplier $e^{-iu h(\xi)}$ has modulus one, so extending $f$ by zero, Cauchy–Schwarz and Plancherel give
$$
 |F(iu)|\le (2\pi)^{d/2}|u|^{-d/2}\|f\|_2\|g\|_2.
$$
For $\epsilon>0$ apply the maximum modulus principle on growing right half-disks to
$$
 \frac{\zeta^{d/2}}{(1+\epsilon\zeta)^d}F(\zeta).
$$
Use the branch real positive for $\zeta>0$, holomorphic on the open right half-plane and continuous on the closure with value zero for the power at the origin. The bound on the imaginary axis is $(2\pi)^{d/2}\|f\|_2\|g\|_2$ and the function tends uniformly to zero on the semicircles as their radii tend to infinity, since $|1+\epsilon\zeta|\ge\epsilon|\zeta|$ there. Evaluating at $1$ and sending $\epsilon$ to zero gives (3) by duality; the defining integral already makes $Lf$ locally bounded.

## 2. The common-cap operator

Define the nonnegative symmetric kernel
$$
 A(x,y)=\int_{\mathbb R^d}e^{\langle x+y,\xi\rangle-2h(\xi)}\,d\xi .
$$
For nonnegative $f,g\in L^2(K)$, Tonelli and (3) yield
$$
 \int_K\int_K A(x,y)f(x)g(y)\,dx\,dy
 =\int_{\mathbb R^d}Lf(\xi)Lg(\xi)\,d\xi
 \le (2\pi)^d\|f\|_2\|g\|_2 .
 \tag{4}
$$
No convergence at exceptional boundary pairs is needed.

For $z=(x+y)/2$ in the interior of $K$, let $D=K-z$ and $M_z=K\cap(2z-K)$. Then
$$
 A(x,y)=\frac{d!}{2^d}|D^\circ|
 \ \ge\ \frac{1}{d!\,|M_z|},
 \tag{5}
$$
where $D^\circ=\{\xi:h_D(\xi)\le1\}$ is the polar. For the equality, integrate $e^{-2 h_D(\xi)}$ using $|\{\xi:h_D(\xi)\le s\}|=s^d |D^\circ|$ for $s\ge0$.

For the inequality choose $v_1,\ldots,v_d$ in $D^\circ$ maximizing the absolute determinant $a>0$, and denote their dual basis by $v_1^*,\ldots,v_d^*$. Every vector of $D^\circ$ has all its coefficients in this basis of $v_i$ bounded in absolute value by one, by replacing one column of the determinant. Hence each $\pm v_i^*$ belongs to $D$ by bipolarity, and their convex hull lies in $D\cap(-D)=M_z-z$. Also $D^\circ$ contains the simplex spanned by $0,v_1,\ldots,v_d$. Thus
$$
 |M_z|\ge \frac{2^d}{d!a},\qquad |D^\circ|\ge\frac{a}{d!},
$$
which gives (5).

For $t>0$, write $R_t(x,y)=1$ if $x,y$ lie in a common cap of volume at most $t$, and $0$ otherwise. This is a measurable relation: one can minimize the volume of a cap containing the points over the compact sphere of directions, cutting through the one of the two points needed to include both. The cap volumes depend continuously on direction and offset. The same observation applies to any fixed finite tuple.

If $R_t(x,y)=1$ then $z$ lies in the same cap. A halfspace containing the center $z$ of the centrally symmetric region $M_z$ contains at least half its volume, so $|M_z|\le2t$. By (5),
$$
 R_t(x,y)\le 2d!\,t\,A(x,y)
 \quad\text{for almost every }(x,y)\in K^2.
$$
Consequently (4) bounds the $L^2(K)$ operator norm of $R_t$ by $2d!(2\pi)^d t$, by testing against absolute values. Put
$$
 V_t(x)=\int_K R_t(x,y)\,dy .
$$
Since $R_t$ is supported on $W(t)\times W(t)$, we have $V_t=R_t\mathbf1_{W(t)}$ in operator notation. Therefore
$$
 \boxed{\qquad \int_K V_t^2\lesssim_d t^2 w(t),\qquad
 \int_K V_t\lesssim_d t\,w(t).\qquad}
 \tag{6}
$$
The second bound follows also from the first and Cauchy–Schwarz on $W(t)$.

## 3. Counting tuples through their barycenters

For a fixed $x$ and $1\le q\le d$, the measure of ordered $q$-tuples in $K^q$ lying in a common cap of volume at most $t$ with $x$ is at most
$$
 C_d\, t^{q-1} V_t(x).
 \tag{7}
$$
For $q=1$ this is the definition. Otherwise integrate the barycenter $z$ of the tuple, keeping the first $q-1$ points as the other variables (Jacobian $q^d$ for the inverse change). Necessarily $R_t(x,z)=1$. Each point $b$ lies in $z+(q-1)(M_z-z)$, since $z-(b-z)/(q-1)$ is the centroid of the other points and $z+(b-z)/(q-1)$ belongs to $[z,b]$. As $|M_z|\le2t$, bounding the $q-1$ free integrations proves (7).

## 4. The second moment of the visible facets

Add an independent uniform point $x$ to $K_n$. Almost surely the points are in general position. A visible facet $F$ of $K_n$ is one with $x$ strictly on the exterior side of its supporting plane. Write $C_F$ for the corresponding closed exterior cap of $K$. Set $t_j=2^j/n$ for $j\ge0$. Let $H_j$ count visible facets with $|C_F|\in(t_j/2,t_j]$, except that $H_0$ counts all with $|C_F|\le1/n$. We claim
$$
 \mathbb E H_j^2\lesssim_d (1+nt_j)^{2d} e^{-c n t_j} w(t_j)
 \tag{8}
$$
for an absolute $c>0$ and $n\ge4d$.

Put $t=t_j$. Expand the square into ordered pairs of defining $d$-subsets of the sample with overlap $l$, $0\le l\le d$. There are at most $C_d n^{2d-l}$ such pairs at each $l$. Fix $x$ and condition on the $2d-l$ defining points. The sides of their hyperplanes containing $x$ are determined almost surely. If the pair contributes, the remaining sample must avoid the open exterior caps, and for $j\ge1$ at least one such cap has volume greater than $t/2$. The conditional probability of the required avoidance is at most $e^{-cnt}$, say with $c=1/4$. For $j=0$ the trivial bound one costs at most a constant factor in this estimate.

For $l<d$ apply (7) to the first $d$ points and separately to the $d-l$ fresh points in the second subset, ignoring the shared points in this second test. Indeed the fresh points still have to lie with $x$ in a common cap of volume at most $t$. For fixed $x$ these two tests are on disjoint sets of independent variables. Thus the measure of allowable defining points is at most
$$
 C_d\,t^{2d-l-2}V_t(x)^2 .
$$
By (6) its integral over $x$ is at most $C_d t^{2d-l}w(t)$. For $l=d$ use just one $d$-tuple: (7) and the first-moment bound in (6) give $C_d t^d w(t)$ after integration. Summation proves (8).

## 5. From visible facets to variance

The volume gained is at most $\sum_j t_j H_j$, since the added volume is covered by pyramids from $x$ over the visible facets, each lying in its exterior cap. Indeed a segment from $x$ to the old polytope first meets its boundary on the visible side.

For every face dimension the absolute count change is at most $C_d\sum_j H_j$. To check this when $x$ is outside, each nonvisible old facet persists, by general position. Hence a lost face lies in a visible facet, with at most $2^d$ possibilities per facet by simpliciality. A new face must contain $x$: a supporting hyperplane exposing a face not containing $x$ would expose the same face of the old polytope. Each new facet is the join of $x$ with an old ridge, since its other $d-1$ vertices span the intersection of the supporting hyperplane with the old polytope. Such a ridge borders a visible facet. In fact the normal of the new supporting hyperplane is a strictly positive combination of the normals of the two old facets at that ridge (it exposes exactly the ridge on the old polytope). Evaluating the corresponding supporting inequalities at $x$ gives equality for this combination, with neither individual inequality tight, so one is violated. There are at most $d$ such ridges per visible facet, each giving at most one new facet, and at most $2^d$ faces per new facet. If $x$ is inside there is no change.

By the $L^2$ triangle inequality, (8) and (2),
$$
 \begin{aligned}
 \mathbb E\big(|K_{n+1}|-|K_n|\big)^2 &\lesssim_d n^{-2} w(1/n),\\
 \mathbb E\big(f_i(K_{n+1})-f_i(K_n)\big)^2 &\lesssim_d w(1/n).
 \end{aligned}
 \tag{9}
$$
Indeed after taking square roots and factoring out the respective target scales, each series is bounded by a constant times
$\sum_{j\ge0} 2^j(1+2^j)^d e^{-c2^j/2}2^{dj/2}<\infty$.

For either functional $F$, the Efron–Stein inequality gives
$$
 \operatorname{Var}F(K_n)
 \le n\,\mathbb E\big(F(K_n)-F(K_{n-1})\big)^2
$$
for the nested sample, since, conditional on the other points, the mean squared error of the deletion predictor bounds the conditional variance. Equations (9) and (2) prove the upper estimates for $K_n$.

Let $N$ be Poisson with mean $n$, independent of an infinite sequence of uniform points, and use $K_N$ for $\Pi_n$. In all cases $|F(K_N)|\le C_d(1+N)^d$ almost surely, by general position. Put $a=1$ for volume and $a=0$ for a face count. For $\lfloor n/2\rfloor\le m\le2n$, the $L^2$ triangle inequality and (9) give
$$
 \mathbb E\big(F(K_m)-F(K_n)\big)^2
 \lesssim_d (m-n)^2 n^{-2a} w(1/n),
$$
where (2) and monotonicity compare all the wet-part terms. Hence
$$
 \operatorname{Var}F(K_N)
 \le 2\operatorname{Var}F(K_n)+2\mathbb E\big(F(K_N)-F(K_n)\big)^2
 \lesssim_d n^{1-2a}w(1/n).
$$
Here $\mathbb E(N-n)^2=n$, and the excluded Poisson tails contribute exponentially little by the polynomial bound and Poisson tail inequality, since $w(1/n)\ge1/n$ by taking a cap of that volume. For noninteger means use $\lfloor n\rfloor$ as the reference sample size, replacing $(m-n)^2$ by $(m-\lfloor n\rfloor)^2$ and using $\mathbb E(N-\lfloor n\rfloor)^2\le n+1$. This proves the remaining upper bounds in (1).

## Reproducibility

This is an analytic proof. No computation, simulation or finite certificate is needed.
