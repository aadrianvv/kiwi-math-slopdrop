# Sharp moment bounds for the intrinsic-volume metric of log-concave random hulls

Research draft.

## 1. Result

Let $\nu$ be any full-dimensional log-concave probability law on $\mathbb R^d$. Let $P_n$ be the convex hull of $n$ iid samples, or the hull of a Poisson process of intensity $n\nu$. For $n>e$ put
$$
 D_n=\{x:\inf_{H\ni x}\nu(H)\ge 1/n\},\qquad
 Z_N:\quad h_{Z_N}(u)=\mathbb E\max_{1\le i\le N}u\cdot X_i,
 \quad N=\lceil n\rceil ,
$$
where $H$ ranges over closed halfspaces and $X_i$ are iid with law $\nu$. Thus $D_n$ is a floating body and $Z_N$ is the expected convex hull in the sense of support functions, also used as a deterministic reference in the Poisson model. The support function is finite, continuous and sublinear.

Write $\pi_E$ for orthogonal projection onto a linear subspace $E$, and $|\,\cdot\,|_j$ for Lebesgue measure in dimension $j$. Let $\omega$ be any nonzero finite nonnegative Borel measure on the disjoint union of the Grassmannians of dimensions $1,\ldots,d$. Define
$$
 F(P)=\int|\pi_E P|_j\,d\omega(E),\qquad
 \delta_\omega(P,Q)=\int|\pi_E P\mathbin{\triangle}\pi_E Q|_j\,d\omega(E),
 \qquad j=\dim E ,
$$
using the empty projection for the empty hull. Let $m$ be the largest dimension charged by $\omega$. For the Kubota measure in dimension $j$ these are $V_j$ and the [Besau–Hoehner intrinsic volume metric, Definition 1.1](https://arxiv.org/pdf/2208.13927#page=2), not the generally different expression $V_j(P)+V_j(Q)-2V_j(P\cap Q)$.

**Theorem.** In either sampling model, for either $B_n=D_n$ or $B_n=Z_N$, put
$$
 L=\log n,\qquad R_m(p,n)=\frac pL\left(1+\frac pL\right)^{m-1}.
$$
For all sufficiently large $n$ depending **only on $m$**, and every real $p\ge1$,
$$
 \begin{split}
   &|\mathbb E F(P_n)-F(B_n)|\le C_m F(B_n)/L,\\
   &\boxed{\displaystyle
       \sup_\nu\frac{\|\delta_\omega(P_n,B_n)\|_p}{F(B_n)}
       \ \asymp_m\
       \sup_\nu\frac{\|F(P_n)-\mathbb E F(P_n)\|_p}{\mathbb E F(P_n)}
       \ \asymp_m\ R_m(p,n).}
 \end{split}\tag{1}
$$
All suprema are over the stated laws in the given ambient dimension, for **each fixed** $\omega$. There is no dependence of the comparison constants on $d$ beyond $m$, on eccentricity, or on $\omega$. In particular the largest possible relative variance of $V_j$, $1\le j\le d$, has order $(\log n)^{-2}$, with constants depending only on $j$. The upper bounds apply to each law, whereas the lower bounds are worst-case statements. These are estimates for Euclidean projection volumes, not for the sampling probability of the hull.

[Fresen–Vitale, Theorems 1 and 3, Corollary 2](https://arxiv.org/pdf/1402.2718#page=3) establish concentration by simultaneous body inclusions and a deterministic comparison of the two reference bodies. At fixed dimension the relative error scale in their displayed simultaneous estimates is of order $\log\log n/\log n$. We use their deterministic comparison (recalled below in a convenient form) but do **not** seek simultaneous inclusions with the error in (1). Instead we integrate pointwise probabilities of disagreement, using the containment theorem of [Hayakawa–Lyons–Oberhauser, Theorem 16](https://arxiv.org/pdf/2101.04250#page=14). This removes the need for an angular net. [Pafis–Pandis, Theorem 1.1](https://arxiv.org/pdf/2608.21663#page=4) obtain law-specific lower bounds for rotationally invariant full-support samples. The result here is a sharp worst-case moment bound over general log-concave laws and fixed nonnegative projection mixtures; it is not a two-sided variance equivalent for each rotational law.

## 2. Projected laws and floating bodies

Translate the law to mean zero. For the whole law or any of its nontrivial orthogonal projections write $v(x)$ for halfspace depth in that space. The one-dimensional marginals have log-concave densities, by Prékopa's theorem, and their distribution and survival functions are log-concave. For a centered such marginal $Y$ with survival function $q$, Jensen gives
$$
                  \log q(0)\ge\mathbb E\log q(Y)=-1
$$
since $q(Y)$ is uniform on $(0,1)$. Consequently $v(0)\ge e^{-1}$. Depth is the minimum, over unit directions, of survival functions at the corresponding scalar coordinates, so is log-concave. It is continuous by compactness and joint continuity of the halfspace probabilities, as hyperplanes are null. The floating body $\{v\ge1/n\}$ is a convex body containing zero in its interior: boundedness follows by using the radial direction for points of large norm. At every boundary point its depth is $1/n$.

Here is the deterministic comparison in any of these spaces. For a unit direction let $a>0$ be the unique cutoff with $q(a)=1/n$. Concavity of $\log q$ gives
$$
             q(ra)\le n^{-1}\exp(-(L-1)(r-1)),\qquad r\ge1.
$$
Thus the expected maximum of $N$ independent copies of $Y$ is at most $a(1+2/(L-1))$, by integrating the positive excess above $a$ and using $N/n\le2$. It is at least $a$: the distribution function of the maximum is log-concave, takes value $(1-1/n)^N<e^{-1}$ at $a$, and by the same Jensen argument is at least $e^{-1}$ at the expectation. Intersecting supporting halfspaces gives
$$
                   D_n\subset Z_N\subset(1+2/(L-1))D_n .
 \tag{2}
$$
This proof also covers nonintegral Poisson parameters.

For a $j$-plane $E$, denote the floating body **of the projected law** by $D_{n,E}$. It need not equal $\pi_E D_n$. The expected convex hull, however, commutes with projection by its support function. Applying (2) to the whole and projected laws thus shows, for either reference body, that both $\pi_E B_n$ and $D_{n,E}$ lie between $(1+2/(L-1))^{-1}\pi_E Z_N$ and $\pi_E Z_N$. In particular
$$
 |\pi_E B_n\triangle D_{n,E}|_j\le C_j|\pi_E B_n|_j/L,\qquad
          |D_{n,E}|_j\asymp_j|\pi_E B_n|_j
 \tag{3}
$$
for $L\ge2$, independently of the ambient dimension.

## 3. Radial disagreement, including large moments

Fix $E$, and use $v$ for the depth of the projected law. For $P=\pi_E P_n$ and every $x\in E$,
$$
 \Pr(x\in P)\le n v(x),\qquad
 \Pr(x\notin P)\le C e^{-c n v(x)/j}.
 \tag{4}
$$
For the first bound the minimizing halfspace must be hit. For the second, if $v(x)>0$, Theorem 16 cited above shows that the hull of a block of $\lceil3j/v(x)\rceil$ iid projected points contains $x$ with probability at least $1/2$. Use disjoint blocks. For a Poisson sample one can first exclude a count below $n/2$, at cost $e^{-c n}$, and use the same argument conditional on the count. The bounds are trivial for depth zero with $C\ge1$.

Put $D=D_{n,E}$. On each ray let $y\in\partial D$ be its boundary point. Log-concavity gives
$$
  n v(ry)\ge e^{(L-1)(1-r)}\quad(0\le r\le1),
  \qquad n v(ry)\le e^{-(L-1)(r-1)}\quad(r\ge1).
$$
By Minkowski's integral inequality, the $L^p$ norm of $|P\triangle D|_j$ is at most the integral of the disagreement probability to power $1/p$. Applying (4) and integrating radially, then dividing by $|D|_j$, bounds the ratio by
$$
 C j\int_0^1 r^{j-1}\exp\!\left(-\frac{c}{jp}e^{(L-1)(1-r)}\right)\,dr
       + j\int_1^\infty r^{j-1}e^{-(L-1)(r-1)/p}\,dr .
 \tag{5}
$$
Indeed along a unit direction $u$ the substitution $x=r\,\rho_D(u)u$ gives a factor $\rho_D(u)^j$, which cancels in the ratio. This is why long and short radii need no separate estimates.

The first integral with its prefactor is $O(j\log(2jp)/(L-1))$ by the substitution $w=(L-1)(1-r)$ and splitting at $\log(2jp)$. The second term equals
$$
                 \sum_{i=1}^j\frac{j!}{(j-i)!}
                                   \left(\frac{p}{L-1}\right)^i .
$$
In particular (5) is $O_j(R_j(p,n))$ for **all** $p\ge1$, $L\ge2$. Combining with (3) and using Minkowski once more gives
$$
                 \|\delta_\omega(P_n,B_n)\|_p
                              \le C_m R_m(p,n) F(B_n).
 \tag{6}
$$
Since $|F(P_n)-F(B_n)|\le\delta_\omega(P_n,B_n)$, taking $p=1$ proves the mean assertion. Hence for large $n$ the two denominators in (1) are comparable. Also
$$
      \|F(P_n)-\mathbb EF(P_n)\|_p\le2\|\delta_\omega(P_n,B_n)\|_p .
 \tag{7}
$$
It remains to give the lower bound for centered fluctuations.

## 4. Two full-dimensional examples in dimension $m$

First take the statistic to be ordinary volume in $\mathbb R^m$. All constants in this section may depend on $m$. Denote the volume by $Y$.

For $1\le p\le L$, take independent coordinates consisting of an exponential of rate one and a uniform vector in $[-1,1]^{m-1}$ (no further coordinates when $m=1$). Then $\mathbb E Y\le C L$ by bounding the hull by its containing box: the maximum first coordinate, taken as zero on an empty sample, has upper tail at most $\min(1,n e^{-t})$ for $t\ge0$.

With probability at least $c>0$ there is exactly one point above first coordinate $L$, and the hull of those below contains the ball of radius $\eta>0$ centered at $(L-2,0)$. Indeed the upper region has mass $1/n$. Below it prescribe hits in $m+1$ fixed small disjoint balls about the vertices of a translated simplex enclosing this latter ball with strict margin, inside $(L-3,L-1)\times(-1,1)^{m-1}$. Each small ball has mass between $c/n$ and $C/n$. Even requiring one point in each and exactly one above $L$ has probability bounded below by the multinomial or Poisson formula. Take $\eta<1/4$.

On this event keep the lower configuration and the upper point’s lateral coordinate unchanged and resample just its excess over $L$. That excess is exponential of rate one, independent of the uniform lateral coordinate and of the lower configuration. Off the event keep the sample unchanged. This gives a second volume $Y'$ with the same marginal distribution as $Y$; in the iid case one can condition also on which label is above $L$. With probability at least $c e^{-C p}$ the event holds, the original upper point has height in $[L,L+1]$, and the replacement has height in $[L+10p,L+10p+1]$; we include in this probability the requirement that the shared lateral coordinate have norm at most $\eta/2$.

The old upper point then lies between a point of the lower hull with the same lateral coordinate and the replacement. The hull only grows. Its gain above height $L+1$ has volume at least $c p$: take the cone from the replacement over the $(m-1)$-ball of radius $\eta$ at height $L-2$ in the lower hull. Its portion above $L+1$ has a fixed positive fraction of its volume, as follows by similar sections. In dimension one use the interval. Thus
$$
       2\|Y-\mathbb E Y\|_p\ge\|Y-Y'\|_p\ge c p .
$$
This proves the required order in this range.

For $p\ge L$, use $m$ independent two-sided exponentials with density $\frac12e^{-|x|}$ in each coordinate. Again by a containing box and the exponential union bound, $\mathbb E Y\le C_m L^m$: integrate the $m$th power of the largest absolute sample coordinate using the tail $\min(1,m n e^{-t})$. With probability at least $c_m e^{-C_m' p}$ the hull contains a simplex with one vertex in a small fixed ball about zero and others in such balls about $A p e_i$, $1\le i\le m$, in the standard basis. Here $A$ is any sufficiently large fixed constant depending on $m$. For iid sampling prescribe the first $m+1$ points; in the Poisson model condition on at least $m+1$ points and use a random ordering. These ball probabilities have the asserted exponential lower bounds by the density formula. Uniformly in the choices of points the simplex volume is at least $(A p)^m/(2m!)$ by continuity of the determinant after division by $A p$. Choose $A$ so this is at least $2C_m p^m$. It follows that
$$
                       \|Y-\mathbb E Y\|_p\ge c_m p^m .
$$
The two laws are log-concave and give the centered relative lower bound $c_m R_m(p,n)$ throughout the required ranges.

## 5. Any prescribed positive mixture, in any ambient dimension

Let $\omega_m$ denote the nonzero restriction to the $m$-planes. Choose an $m$-plane $U$ with
$$
               a=\int |\det(\pi_E|_U)|\,d\omega_m(E)>0,
$$
using orthonormal coordinates in each plane. Indeed for each fixed $E$ the determinant is positive in absolute value for almost every Haar $U$, so use Fubini. Place either example of §4 isometrically in $U$ and add an independent uniform vector in the radius-$\epsilon$ ball of $U^\perp$, omitting this step for $d=m$. For each $\epsilon>0$ this gives an admissible full-dimensional law. Couple all samples with the same count and the same underlying points, scaling just the extra coordinates. The $m$-dimensional part of $F(P_n)$ converges as $\epsilon\downarrow0$ to $aY$ almost surely and in $L^p$, by Hausdorff continuity of projected volume and domination by a constant times one plus the $m$th power of the maximum sample norm for $0<\epsilon\le1$. This maximum has all finite moments, also with the Poisson count. The means converge to $a\mathbb E Y>0$.

For each fixed $\epsilon$ first dilate the entire law by a factor $T\to\infty$. After division by $T^m$ all lower-dimensional terms tend to zero in $L^p$, leaving precisely the $m$-dimensional part. Relative centered moments are unaffected by dividing the statistic by a constant. Taking first this limit and then $\epsilon\downarrow0$ proves that the supremum of those moments divided by the mean is at least the centered relative norm for the example in §4, independently of $a$ and $d$. Now (6)–(7) and the mean comparison prove (1).
