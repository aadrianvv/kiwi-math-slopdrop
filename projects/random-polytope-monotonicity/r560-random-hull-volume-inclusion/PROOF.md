# Eventual strict inclusion monotonicity of the volume of a random hull

For a convex body $K\subset\mathbb R^d$ (compact, with nonempty interior), let $P_n(K)$ be the convex hull of $n$ independent uniform points in $K$. Write
$$
 F_{n,p}(K)=\mathbb E\big[|P_n(K)|^p\big],\qquad a=\frac{2}{d+1},
$$
where $|\cdot|$ denotes **unnormalized** $d$-volume.

**Theorem.** Let $d\ge2$. There exist $c_d,C_d>0$ and $N_d<\infty$ depending only on the dimension such that for all convex bodies $K\subseteq L$, $n\ge N_d$, and $0<p\le c_d n^a\log n$,
$$
 F_{n,p}(L)-F_{n,p}(K)
 \ \ge\ c_d e^{-C_d p n^{-a}} \big(|L|^p-|K|^p\big).
 \tag{1}
$$
In particular the mean volume is strictly increasing under proper inclusion for all sufficiently large sample sizes, with a dimension-only threshold.

Two distinctions concerning the range of powers:
* For a sequence $p_n>0$, a **uniform positive coefficient** in front of $|L|^{p_n}-|K|^{p_n}$ for all sufficiently large $n$ and all nested pairs (with constants allowed to depend on the bound for $p_n/n^a$) exists exactly when $p_n=O(n^a)$.
* At any fixed $n\ge d+1$ there are convex bodies $K\subsetneq L$ for which $F_{n,p}(K)>F_{n,p}(L)$ for all sufficiently large $p$. We do not locate the sharp threshold for just the sign as $n$ grows.

This answers the large-sample question of [Beermann and Reitzner, §2, p.1](https://arxiv.org/pdf/1706.08342#page=1). The case $n=d+1$ is the random simplex problem: [Rademacher](https://arxiv.org/pdf/1008.3944) proved mean monotonicity in the plane and found counterexamples in dimensions at least four; [Kunis, Reichenwallner and Reitzner](https://arxiv.org/pdf/1612.01893) gave the three-dimensional counterexample. See also [Reichenwallner and Reitzner](https://arxiv.org/pdf/1601.07295) on higher moments. The principle of comparing insertion of a fixed boundary point with insertion of a uniform point goes back to [Rademacher, Lemma 12 and Proposition 16](https://arxiv.org/pdf/1008.3944#page=8). Here we estimate the difference uniformly for large samples and integrate it by an elementary shell argument. Neither normalized-volume extremizers nor symmetric hulls are at issue.

## 1. Inserting any exterior point

Let $A$ be a convex body, let $X_1,\ldots,X_n$ be independent uniform points in $A$, and put $H_m=[X_1,\ldots,X_m]$, $V_m=|H_m|/|A|$, where brackets denote convex hull. There are constants $b,\rho>0$ depending only on $d$ such that for every $x\notin\operatorname{int}A$ and $n\ge 2d$,
$$
 \Pr\left\{\frac{|[H_{n-1},x]|}{|A|}-V_{n-1}\ge b/n\right\}\ge\rho.
 \tag{2}
$$

Choose a nonconstant affine function $v$ vanishing at $x$ and nonnegative on $A$, by separation. Choose $h>0$ so $C=A\cap\{v\le h\}$ has volume $|A|/n$. Put $\delta=1/(2d)$ and
$$
 D=C\cap\{v\ge\delta h\}.
$$
For $z\in A$ with $v(z)=h$ we have $(1-\delta)C+\delta z\subset D$, so $|D|\ge|C|/2$. With probability at least $e^{-1}4^{-d}/d!$, exactly $d$ of the first $n-1$ points lie in $D$ and all the rest outside $C$: use
$$
 \binom{n-1}{d}(|D|/|A|)^d(1-1/n)^{n-1-d}.
$$
The selected points $Y_1,\ldots,Y_d$ are then independent uniform in $D$, ordered by their labels.

For **any** $x$, conditionally with probability at least $2^{-d}$,
$$
 |[x,Y_1,\ldots,Y_d]|\ge (2d)^{-2d}|D|/d!.
 \tag{3}
$$
Indeed, put $D$ by an affine transformation between the unit ball and its concentric $d$-fold dilate, using John's theorem. Each one-dimensional orthogonal marginal of uniform measure on $D$ has density at most $d/2$: every section, coned to the two opposite support planes, gives volume at least its area times the width divided by $d$. At step $i$ take a unit normal to the span of $Y_j-x$, $j<i$. The component of $Y_i-x$ in that direction has absolute value at least $1/(2d)$ with conditional probability at least $1/2$. Multiply the successive heights and use $|D|\le(2d)^d$ in this position. Volume ratios are affine invariant, proving (3).

The old hull lies in $\{v\ge\delta h\}$. The simplex in (3) shrunk about $x$ by factor $\delta$ lies in $\{v\le\delta h\}$ and inside the new hull. Thus (2) holds with $b=(2d)^{-3d}/(2d!)$ and $\rho=e^{-1}8^{-d}/d!$. This uses no regularity at the supporting point.

## 2. Typical insertion and the effect of taking powers

We use the classical uniform expected missing-volume bound
$$
 \mathbb E(1-V_m)\le C m^{-a},
 \tag{4}
$$
with $C$ depending only on $d$; see [Bárány, (6.3) and the Groemer comparison immediately following it](https://www.renyi.hu/~barany/cikkek/rsurv.pdf#page=7). Constants in the proof may change with $d$.

First,
$$
 \mathbb E(V_n-V_{n-1})\le C n^{-1-a}.
 \tag{5}
$$
Indeed, for a fixed point $y$ in the hull of the $n$ samples, at most $d+1$ labels can be essential to its containment by Carathéodory's theorem. None are essential if $y$ belongs to both hulls in a fixed partition into two halves of sizes $\lfloor n/2\rfloor,\lceil n/2\rceil$. Integrating the essential-label count against uniform measure on $A$ and taking expectations gives $n\mathbb E(V_n-V_{n-1})$ on the left, at most $d+1$ times the sum of the two expected missing fractions on the right.

Consequently for all $p>0$ and sufficiently large $n$,
$$
 \mathbb E(V_n^p-V_{n-1}^p)\le C p n^{-1-a}.
 \tag{6}
$$
For $p\ge1$ use (5) directly. For $0<p<1$ the derivative on $[1/2,1]$ is at most $2p$. On $\{V_{n-1}<1/2\}$ the gain is bounded by $p(-\log V_{n-1})$, whose contribution is $O_d(p e^{-c n})$. To see this, the first $d+1$ points have $\mathbb E[-\log V_{d+1}]\le C$ uniformly: repeat the successive-height argument in (3) in John position for $A$ with $x=X_1$, using that the conditional probability of a height below $s$ is at most $ds$ and integrating the negative part of the logarithm. The remaining $n-d-2$ points among the first $n-1$ contain independent disjoint blocks of a fixed length $m_d$ for which $\Pr(V_{m_d}<1/2)\le1/2$ by (4). All blocks must fail, independently of the first simplex, proving the estimate.

For $x\notin\operatorname{int}A$, choose $M=M_d$ large enough in (4) that the event of (2) intersects $\{V_{n-1}\ge1-Mn^{-a}\}$ with probability at least $\rho/2$. For $n$ so large that $Mn^{-a}\le1/2$, the derivative of $t^p$ between $V_{n-1}$ and $V_{n-1}+b/n$ on this event is at least
$$
 \tfrac12 p e^{-2M p n^{-a}}.
$$
For $p\ge1$ use the lower endpoint and for $p<1$ use that the upper endpoint is at most two. Thus
$$
 \mathbb E\left[\left(\frac{|[H_{n-1},x]|}{|A|}\right)^p - V_n^p\right]
 \ge \frac{p}{n}\left(\frac{b\rho}{4}e^{-2M p n^{-a}} - C n^{-a}\right)
 \ge \frac{p}{n}\,g,
 \qquad g=\frac{b\rho}{8}e^{-2M p n^{-a}},
 \tag{7}
$$
provided $p\le a n^a\log n/(4M)$ and $n$ exceeds a dimension-only threshold. Indeed the exponential is then at least $n^{-a/2}$.

## 3. Nested bodies without a boundary variation formula

For $A\subset B$ write $s=|A|$, $r=|B|$ and $q=(r-s)/r$. A uniform sample in $B$ is a mixture of a uniform point in $A$ and one in $B\setminus A$ with respective probabilities $1-q,q$. Conditional on no points from the difference, the moment is $F_{n,p}(A)$. Conditional on exactly one, its excess over this moment is at least $(p/n)g s^p$ by (7). The probability of at least two is at most $\binom n2q^2$ and the loss in that case is at most $s^p$. Hence
$$
 F_{n,p}(B)-F_{n,p}(A)\ge
 pg s^p q(1-q)^{n-1}-\binom n2 s^p q^2.
$$
Apply this to successive bodies on the nested path $(1-t)K+tL$, $0\le t\le1$, partitioned with volume mesh tending to zero (the volumes are continuous). For fixed $n,p,K,L$ the quadratic errors sum to zero in the limit since $s\ge |K|>0$. The first sum tends to
$$
 g\int_{|K|}^{|L|}p s^{p-1}\,ds=g(|L|^p-|K|^p).
$$
This proves (1), decreasing the constant $c_d$ if needed.

## 4. The coefficient scale and failure for unrestricted powers

A bounded ratio $p_n/n^a$ suffices for a uniform positive coefficient by (1). For necessity take a unit ball and its double. By homogeneity the coefficient cannot exceed $\mathbb E V_n^{p_n}$ for the ball. Let $0<\varepsilon<1$, $h=\varepsilon n^{-a}$. In any direction the probability that the hull reaches support height $1-h$ is at most $C n h^{(d+1)/2}=C\varepsilon^{(d+1)/2}$ by the elementary ball-cap volume bound. Except on an event of probability at most $2C\varepsilon^{(d+1)/2}$, at least half the directions have smaller support, by Fubini and Markov. The outer radial segments of length $h$ there are missed, so $V_n\le1-h/2$. Along a subsequence with $p_n/n^a\to\infty$, first take $n\to\infty$, then $\varepsilon\downarrow0$, obtaining $\mathbb E V_n^{p_n}\to0$.

Finally fix $d\ge2$ and $n\ge d+1$. Take a polytope $A$ with exactly $n$ vertices, for instance the hull of $n$ distinct points on a sphere spanning the space. Fix $x$ in the relative interior of a facet. The maximum volume of a hull of $n$ points of $A$ including $x$ is strictly less than $|A|$, by compactness and the necessity of containing every vertex for equality. Move $x$ a small positive distance outward along the facet normal to $x'$, and let $L=[A,x']$. By continuity the same strict bound by $|A|$ holds for $n$ points of $L$ including $x'$ (otherwise take a sequence of displacements tending to zero and pass to a limit). The new vertex is exposed, so a sufficiently shallow cap at $x'$ consists entirely of points $y$ such that any $n$-point hull in $L$ including $y$ has volume at most some $b'<|A|$. Cut off this cap to obtain $K$ containing $A$. Then
$$
 F_{n,p}(L)\le (|K|/|L|)^n F_{n,p}(K)
       +\big(1-(|K|/|L|)^n\big)(b')^p.
$$
For some $b''>b'$ the hull in $K$ has volume at least $b''$ with positive probability by sampling near the $n$ vertices of $A$. Thus $F_{n,p}(K)>(b')^p$ for all sufficiently large $p$, proving the last assertion.

## Reviewed companion from the December campaign

PASS R560 upgrade only. Proper intrinsic volumes lack uniform eventual inclusion monotonicity at every n≥2, all positive proper intrinsic powers j≤min(d−1,n−1) simultaneously, nested symmetric polytopes or smooth positive-curvature; no fixed pair infinite subsequence and no full-volume contradiction. Verified compressed cube vs wedge marginal density (2−|x1|)/3, strict stochastic radius reduction; projected hull volume convex in one moving coordinate via visible-facet pyramids (including lower-dimensional hull), sign average monotone, strict on positive-probability base simplex event and near coordinate planes using Kubota; convex powers preserve strictness by Jensen, finite list transfer via compression continuity and common positive support smoothing. Prior Reichenwallner 2017 small sample sizes/relative surface area and thin extrusion credited, different all-n projected-law mechanism. Attach only this manuscript, positive volume already R560. See [rademacher-proper-intrinsic-volume-no-uniform-inclusion-threshold](supporting/rademacher-proper-intrinsic-volume-no-uniform-inclusion-threshold.md).
