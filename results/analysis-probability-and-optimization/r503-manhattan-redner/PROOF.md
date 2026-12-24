# An exploration bound for the two-dimensional randomly oriented Manhattan walk

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r503.md). This is not peer review or formal verification.

**Partial result on the annealed displacement.** [Redner (1989), p. 290](https://sites.santafe.edu/~redner/pubs/pdf/PD38-287.pdf#page=4) predicts displacement exponent $2/3$ for the isotropic random Manhattan system. [Ledger, Tóth and Valkó, Theorem 1.1 and the discussion following it](https://arxiv.org/pdf/1802.01558v2#page=2) formulate the annealed mean-square prediction as order $t^{4/3}$ and prove Laplace bounds with powers $9/4$ and $5/2$. Their implications include a pointwise upper bound of order $t^{3/2}$ and a Cesàro lower bound of order $t^{5/4}$, not a pointwise lower bound of the same power by that transfer. [Mejía-Monasterio, Nechaev, Oshanin and Vasilyev](https://arxiv.org/abs/1912.03169) give numerical evidence; [Bou-Rabee and Peres](https://arxiv.org/abs/2609.07621) prove transience for the same walk, not its moment exponents. [Nguyen](https://arxiv.org/abs/2608.21701) treats the distinct critical dimension three.

The model also differs from the deterministic alternating Manhattan lattice, for which [Beaton and Holmes give an explicit mean-square formula](https://arxiv.org/abs/2206.12999), and from the partially oriented Matheron–de Marsily model.

We establish a pointwise lower bound of order $n^{5/4}$, improve the all-scale averaged lower exponent to $17/13$ up to logarithms, and attain the conjectural **lower** exponent along a sequence of times. This does not prove the conjectured two-sided growth or a distributional scaling limit.

## 1. Statements

Give each row $y$ and each column $x$ of the square lattice independent fair signs $\xi_y,\eta_x$. A walker $(X_k,Y_k)$ started at zero takes at each step either the horizontal step $\xi_{Y_k}$ or the vertical step $\eta_{X_k}$, by a fresh fair coin. Write $m(n)=\mathbb E X_n^2=\mathbb E Y_n^2$, so the annealed mean squared displacement equals $2m(n)$. There are absolute positive constants such that for $n\ge2$,
$$
 \begin{split}
 c n^{5/4}\le m(n)&\le C n^{3/2},\\
 A(n):=\frac1n\sum_{k=1}^n m(k)&\ge c n^{17/13}(\log n)^{-4/13},\\
 \limsup_{n\to\infty}\frac{m(n)}{n^{4/3}}&>0 .                   \tag{1}
 \end{split}
$$
If, in addition, a common bound $m(n)\le Cn^{4/3}$ holds for all sufficiently large $n$, then $m(n)\ge c' n^{4/3}$ for all sufficiently large $n$. The same pointwise and averaged assertions hold in continuous time with a rate-one clock for each coordinate (total jump rate two) and time integrals in place of discrete sums. In particular, for the Laplace transform $D(\lambda)$ of the annealed mean squared displacement in continuous time,
$$
 D(\lambda)\gtrsim \lambda^{-30/13}|\log\lambda|^{-4/13}
       \quad (\lambda\downarrow0),\qquad
 \limsup_{\lambda\downarrow0}\lambda^{7/3}D(\lambda)>0.            \tag{2}
$$

## 2. An information inequality

Give the horizontal signs mean $b$ instead, keeping them independent and $|b|<1$. The environment seen from the walker is stationary also under this tilt. Indeed each of the two maps shifting the environment by its prescribed step preserves this measure: the choice of sign for a given coordinate is invariant under shifts along that coordinate. This also proves stationarity of the increments under the annealed law.

Under the tilt $\mathbb E_b X_n=nb/2$. Reveal signs only when the corresponding step is made on a line not previously used in that direction. Let $V_n$ be the set of distinct rows used for horizontal steps by time $n$. The likelihood ratio for the observed history relative to $b=0$ is
$$
 \prod_{y\in V_n}(1+b\xi_y).
$$
Indeed at each first request the next fresh sign is independent of all previous observations. Thus the score at zero is $S_n=\sum_{y\in V_n}\xi_y$ and $\mathbb E S_n^2=\mathbb E|V_n|$ by orthogonality of the newly revealed signs. Differentiating the finite experiment gives
$$
 \mathbb E X_n S_n=n/2,\qquad
 m(n)\,\mathbb E|V_n|\ \ge\ n^2/4.                              \tag{3}
$$
In particular with $R(n)=1+\mathbb E\max_{k\le n}|Y_k|$, we have $m(n)R(n)\ge n^2/8$.

## 3. An upper moment estimate

For $p\ge2$,
$$
 \|X_n\|_p\le C p n^{3/4}.                                       \tag{4}
$$
Here is a direct forward–backward proof. We use the elementary martingale bound
$\|\sum_j d_j\|_p^2\le(p-1)\sum_j\|d_j\|_p^2$ for martingale differences. Indeed the second derivative of $\|A+tB\|_p^2$ is at most $2(p-1)\|B\|_p^2$ by differentiating and applying Hölder (use continuity at a possible zero, where the norm squared along the line is quadratic). The first derivative at zero vanishes for a previous partial sum $A$ and next difference $B$, giving the bound by iteration.

Write $Z_k$ for the stationary environment process and $P$ for its transition operator. Its reverse operator $P^*$ uses the steps opposite to the prescribed directions since the maps are measure preserving bijections. Subtracting conditional means from horizontal increments and using the martingale bound leaves, up to an $O(\sqrt{pn})$ error in $L^p$, the sum of $\xi_0(Z_k)/2$ over $0\le k<n$.

Put $r=\lceil\sqrt n\rceil$ and $\overline\xi=(2r+1)^{-1}\sum_{|j|\le r}\xi_j$. The sum of this average along the environment process costs at most $C n\sqrt{p/r}$ in $L^p$ by stationarity and the sign moment inequality $\|\sum a_j\xi_j\|_p\le\sqrt{p-1}\|a\|_2$, itself a case of the martingale bound.

Choose $F=\sum_j f_j\xi_j$ with finitely supported coefficients satisfying
$$
 (2-P-P^*)F=\xi_0-\overline\xi .
$$
On this linear space $2-P-P^*$ acts as half the one-dimensional positive Laplacian: horizontal shifts do not change the rows, and the vertical shift and its inverse contribute both neighbors. Thus solve
$2 f_j-f_{j-1}-f_{j+1}=2(\mathbf1_{j=0}-(2r+1)^{-1}\mathbf1_{|j|\le r})$
by twice summing from the left. The right side has zero sum and zero first moment, so $f$ is finitely supported, its first differences bounded by an absolute constant and supported on at most $2r+2$ indices. Consequently
$$
 \|F(Z_1)-F(Z_0)\|_p\le C\sqrt{pr},
$$
by bounding the two possible vertical differences separately; horizontal differences vanish.

Now the sum of
$F(Z_{k+1})-PF(Z_k)$ and $F(Z_k)-P^*F(Z_{k+1})$
over $0\le k<n$ is the desired sum of $(2-P-P^*)F(Z_k)$ up to the endpoint difference of $(1-P^*)F$. The two sums are forward and backward martingales with difference norms at most $C\sqrt{pr}$ by conditional Jensen, and each endpoint term has that bound as well. The martingale bound now costs at most $C p\sqrt{nr}$. Combining proves (4).

## 4. Chaining the range

For dyadic $s\le n$, let $D_s$ be the maximum absolute vertical displacement on aligned intervals $[js,(j+1)s]$ in $[0,n]$. Binary expansion gives
$$
 R(n)\le1+\sum_{s\text{ dyadic}\le n}\mathbb E D_s,\qquad
 \mathbb E D_s\le\sqrt{(n/s)m(s)}.                               \tag{5}
$$
The latter inequality uses stationarity and the sum of the squares, not independence. By (4) this yields $R(n)\le C n^{3/4}$, hence the pointwise lower bound by (3). Also, if $m(s)=o(s^{4/3})$, (5) gives $R(n)=o(n^{2/3})$: a fixed initial segment of the sum costs $O(\sqrt n)$ and the rest is bounded by an arbitrarily small multiple of $\sqrt n\sum_{s\text{ dyadic}\le n}s^{1/6}$. This contradicts (3). The same calculation with a big-$O$ upper bound gives the conditional matching lower assertion.

For an all-scale improvement note that $m(s)\le C A(n)$ for $1\le s\le n$. Indeed for $s\ge n/2$ sum $m(s)\le2m(j)+2m(s-j)$ over $0\le j\le s$. For $s<n/2$ sum $m(s)\le2m(j)+2m(j+s)$ over $0\le j\le n-s$. Both use stationary increments. On the other hand (4) with $p=2+\log n$ gives $\mathbb E D_s\le C s^{3/4}\log n$ by summing $p$-th powers. Thus
$$
 R(n)\le 1+C\sum_{s\text{ dyadic}\le n}
           \min\{\sqrt{n A(n)/s},\ s^{3/4}\log n\}
       \le C'(n A(n))^{3/10}(\log n)^{2/5}.
$$
The two geometric sums meet at $s=(n A(n))^{2/5}(\log n)^{-4/5}$. Using $m(n)\le C A(n)$ in (3) proves the second line of (1).

## 5. Continuous time

With one jump rate in each coordinate the position at $t$ is given by the discrete path after an independent $\mathrm{Poisson}(2t)$ number of steps. Since steps have length one, the $L^2$ distance of either coordinate from its value at $\lfloor 2t\rfloor$ steps is $O(\sqrt t)$ for $t\ge1$. By (1) this is negligible relative to its $L^2$ norm. More precisely, for $E(t)=\mathbb E(X(t)^2+Y(t)^2)$, one has $E(t)/(2m(\lfloor2t\rfloor))\to1$ as $t\to\infty$. If $n=\lfloor2T\rfloor$, then $\sum_{k=1}^{n-1}m(k)\ge(n-C)A(n)$ by $m(n)\le CA(n)$, so the possibly incomplete final interval does not affect comparability. Summing over the completed intervals gives $T^{-1}\int_0^T E(t)\,dt\asymp A(n)$ for all sufficiently large $T$. This transfers the pointwise and averaged estimates, the limsup, and the conditional matching lower assertion. For the Laplace transform restrict the integral to $[0,1/\lambda]$ and bound the exponential below by $e^{-1}$; the averaged lower bound and $m(n)\le CA(n)$ prove (2).

All conclusions are annealed. In particular no sign assumption on correlations of velocities, nor any inference of pointwise lower growth from a Laplace lower bound alone, is used.

## Exact checks of the score identity

Run `node check-score.js` in this directory. The script enumerates trajectories through nine steps by default, with exact integer weights; it checks (3)'s score and variance identities and coordinate symmetry. The finite check is not used to derive the asymptotic bounds.
