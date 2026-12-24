# The critical origin-cluster size tail, including its amplitude

Research companion to [ONE-ARM](../r398-triangular-one-arm/PROOF.md). This part does not use a Fourier local limit. We invoke [Camia, *Conformal covariance of connection probabilities and fields in 2D critical percolation*, Theorem 1.1](https://arxiv.org/pdf/2203.08167#page=4) for the existence of the normalized multipoint functions, not for the absolute normalization of the lattice one-arm probability.

Use critical independent site percolation on the triangular lattice of unit nearest-neighbor spacing. Write $\mathcal C$ for the open cluster of zero (empty if zero is closed) and $V=|\mathcal C|$. Put
$$
     a=\frac5{48},\qquad d=2-a=\frac{91}{48},\qquad
              \zeta=\frac ad=\frac5{91}.
$$

**Theorem.** For a constant $c_V\in(0,\infty)$,
$$
                     \mathbb P(V\ge n)\sim c_V n^{-\zeta}.          \tag{1}
$$
This is a pure-power **tail**, not a point probability. The exponents are classical; compare the scaling law for the per-site cluster numbers in [Ziff (2011), (1)](https://arxiv.org/pdf/1101.0807#page=1). We do not address a correction-to-scaling exponent.

## 1. Integrable moment bounds

Use coordinates in the basis $1,e^{i\pi/3}$ of the triangular lattice and let $B_R$ denote the ball of radius $R$ in the maximum norm in these coordinates. This choice is for convenience and can be replaced by Euclidean balls. Let
$$
               V_R(K)=|\mathcal C\cap B_{KR}|,\qquad K\ge 1 ,
$$
counting connectivity **in the whole plane**. The following holds for $R\ge1$ and all integers $p\ge1$:
$$
    R^a\,\mathbb E\big[(V_R(K)/R^d)^p\big]\le C_K^p p! .            \tag{2}
$$
Moreover the left side converges as $R\to\infty$ to
$$
    m_p(K)=\frac{c_*^{p+1}}{v_0^p}
       \int_{(B_K)^p} P_{p+1}(0,x_1,\ldots,x_p)\,dx_1\cdots dx_p , \tag{3}
$$
where $v_0=\sqrt3/2$ is the area of a lattice cell, $dx_i$ is ordinary plane area, $P_j$ denotes Camia's $j$-point function, and $c_*$ is the Euclidean one-arm constant in ONE-ARM. Camia normalizes by the probability of the origin cluster reaching the unit circle in mesh $1/R$, which is asymptotic to $c_*R^{-a}$ by the same bounded-shift sandwich as for Euclidean radius.

Here are details including the dependence on $p$. Expand the moment with $p$ lattice sites in $B_{KR}$ and site zero required to belong to one open cluster. Associate each of the $p$ variable sites divided by $R$ to its cell of area $v_0/R^2$, obtaining an integral with prefactor $v_0^{-p}$ and integrand the connection probability multiplied by $R^{(p+1)a}$. Indeed $a+2p-dp=(p+1)a$. Each parameter $x_i$ ranges over the relevant union of cells inside $B_{K+C}$, and set $x_0=0$. For almost every tuple of distinct points the integrand converges as required by Camia's theorem and ONE-ARM. Boundary sets have area zero.

Write $\delta_i=\min_{j\ne i}|x_i-x_j|$ in Euclidean distance. The integrand is bounded by
$$
                        C^{p+1}\prod_{i=0}^p\delta_i^{-a}.          \tag{4}
$$
Indeed when $R\delta_i$ is larger than a fixed large constant, the corresponding site needs an arm to radius $R\delta_i/10$. These tests use disjoint bits for all such $i$, by the bounded cell diameter in lattice units. The upper bound from ONE-ARM applies. For $R\delta_i$ bounded the trivial probability bound suffices, including repeated assignments of the same site.

Dominate the product in (4) by the sum over $p^{p+1}$ functions $f$ from $\{0,\ldots,p\}$ to itself without fixed points, with factor $|x_i-x_{f(i)}|^{-a}$ per vertex. Each integral costs at most $C_K^{p+1}$. To see this without an exception for the anchored vertex, translate all points by a common uniform shift in a unit-area disk and enlarge the integration box to a fixed bounded set containing all the translated points. We are left with all vertices integrated. Each connected component of the directed graph has a cycle with trees feeding it. Integrate the leaves successively, then a vertex on the cycle using Cauchy–Schwarz (also for a two-cycle, with the same edge twice), then the remaining path. Each integration is bounded by a constant since $2a<2$. As $p^{p+1}\le C^p p!$, (2) follows, and dominated convergence proves (3). The same argument for a subregion such as $B_1\setminus B_{1/2}$ holds with that region in (3).

## 2. A smoothed tail

For fixed $K$ write $Y=V_R(K)/R^d$ and form the finite measures
$$
                  \sigma_R^K(dx)=R^a\,\mathbb E[Y\mathbf1_{\{Y\in dx\}}].
$$
Their masses converge by (3). They have a uniform exponential moment at some positive parameter by (2), and every moment converges by (3). Thus they converge weakly to the unique finite measure with moments $m_{p+1}(K)$, $p=0,1,\ldots$: tightness and the exponential bound justify passage to moments in subsequential limits, and an exponential moment implies uniqueness.

For every continuous bounded $g$ on $[0,\infty)$ vanishing near zero, $g(x)/x$ extends continuously and boundedly to zero. Hence $R^a\mathbb E g(Y)$ has a limit. Replacing $V_R(K)$ by $V$ in this expression costs at most
$$
                 2R^a\|g\|_\infty\,\mathbb P(\mathcal C\not\subset B_{KR})
                       \lesssim \|g\|_\infty K^{-a}
$$
by ONE-ARM. Taking $K\to\infty$ shows that $R^a\mathbb E g(V/R^d)$ has a limit too.

For clarity, $\mathbb P(V\ge R^d)\asymp R^{-a}$. The upper bound follows from (2) with $p=1$, $K=1$ and the radius bound. For the lower bound let $W$ count sites of the cluster in $B_R\setminus B_{R/2}$. Then
$$
  \mathbb E W\gtrsim R^{d-a},\qquad
  \mathbb E W^2\lesssim R^{2d-a},\qquad
  \mathbb P(W>0)\lesssim R^{-a}
$$
by (3) for the positive two-point function, (2) and ONE-ARM respectively. Removing $W< c R^d$ from the expectation costs at most $C c R^{d-a}$; take $c$ small. Cauchy–Schwarz gives $\mathbb P(V\ge cR^d)\gtrsim R^{-a}$. Rescale $R$ by the fixed factor $c^{-1/d}$.

Finally for $\varepsilon>0$ choose $g$ linearly interpolating from zero to one between $1$ and $1+\varepsilon$ and constant outside. The limit just proved lies between $(1+\varepsilon)^{-\zeta}$ times the upper limit of $R^a\mathbb P(V\ge R^d)$ and its lower limit, since $R$ ranges over all large reals. Let $\varepsilon\downarrow0$. This proves (1) and characterizes $c_V$ by the moment and cutoff limits above.
