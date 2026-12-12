# A uniform metric bound for quadratic discrepancy

Write $e(x)=\exp(2\pi i x)$ and let $D_N$ be the discrepancy for all axis-parallel boxes of the first $N$ terms on $\mathbb T^d$.

**Theorem.** For Lebesgue-almost all $\alpha\in\mathbb T^d$, for all $N\ge2$,
$$
 \sup_{\beta,\gamma\in\mathbb T^d}
 ND_N\big(n^2\alpha+n\beta+\gamma:1\le n\le N\big)
 \ll_{\alpha,d}\sqrt N(\log N)^d. \tag{1}
$$
In particular the bound holds simultaneously in every window of length $N$ starting at **any** integer time. For $d=1$ the power of the logarithm is one. The bound is uniform even when the lower coefficients are chosen after seeing $N$ and $\alpha$. It does not settle the optimal logarithmic power.

The key is to take absolute values only after differencing a smooth time block. The price for allowing arbitrary lower coefficients then depends on a nonnegative trigonometric sum. When the frequency is averaged over a sufficiently large box this sum concentrates by the elementary divisor bound for the multiplicative energy of triples. The small boxes are handled together without concentration.

## 1. Uniform smooth sums

For $P=1,2,4,\dots$ put
$$
 K_P(x)=\frac1P\sum_{m\in\mathbb Z} e^{-|m|/P}e(mx),\qquad
 A_P(\theta)=1+\sum_{1\le q\le 2P}K_P(2q\theta).
$$
The geometric series gives $K_P(x)\asymp(1+P^2\|x\|^2)^{-1}$ where $\|x\|$ is distance to the nearest integer. Thus $A_P\ge1$ and $\int_0^1 A_P=3$.

If $\varphi$ is a fixed smooth function supported on $[0,1]$, $P/2<Y\le P$, $a\in\mathbb R$ and $\sigma=\pm1$, then
$$
 \sup_{\lambda\in\mathbb R}
 \left|\sum_{n\in\mathbb Z}\varphi(\sigma(n-a)/Y)e(\theta n^2+\lambda n)\right|
 \ll_\varphi\sqrt{P A_P(\theta)}. \tag{2}
$$
Indeed square the modulus and group pairs by their difference $q$. The diagonal costs $O(P)$ and the sum for $q\ne0$ has linear phase $2q\theta n$ up to a constant. The product of smooth weights has $\ell^1$ norm $O(P)$ and its second finite difference has $\ell^1$ norm $O(1/P)$ by the derivative bounds. Two summations by parts therefore give $O(P K_P(2q\theta))$, proving (2).

Choose a smooth $\chi$ equal to one for $x\le1/4$, zero for $x\ge3/4$, with $\chi(x)+\chi(1-x)=1$, and use $\varphi(x)=\chi(x)-\chi(2x)$. For $1\le n\le N$ telescope from $x=n/(N+1)$ and $1-x$ separately. This decomposes the interval indicator into the weights of (2) with $a=0,N+1$ and $Y=(N+1)2^{-j}$ for $j\ge0$, stopping before $Y<1$ as these terms vanish. Consequently for every dyadic $X\ge N+1$,
$$
 \sup_\lambda\left|\sum_{n=1}^N e(\theta n^2+\lambda n)\right|
 \ll\sum_{P\le X}\sqrt{P A_P(\theta)}, \tag{3}
$$
where $P$ runs over powers of two. In particular the right side has $L^2(d\theta)$ norm $O(\sqrt X)$.

## 2. A variance estimate

Take a dyadic frequency box $\mathcal H$ in which each coordinate is fixed zero or has fixed sign and $H_j\le|h_j|<2H_j$ for dyadic $H_j\ge1$. Exclude the zero vector and let $H=\max H_j$ over active coordinates. For $H,P\le X$,
$$
 \int_{\mathbb T^d}\left|\frac1{|\mathcal H|}\sum_{h\in\mathcal H} A_P(h\cdot\alpha)-3\right|^2d\alpha
 \ll \frac{(1+\log X)^6}{H}. \tag{4}
$$
Indeed, condition on all coordinates of $\alpha$ except one corresponding to $H$. By Jensen it suffices to estimate just the average over that coordinate of $h$, fixing all other entries. Write the phase as $\pm jx+z$, $H\le j<2H$. Remove the constant term of $A_P$. For $m$ in a dyadic block $M\le m<2M$ of positive Fourier indices, the squared $L^2(dx)$ norm of the corresponding contribution to the average is at most
$$
 \frac{e^{-2M/P}}{H^2 P^2}
 \sum_{j,q,m}\#\{(j',q',m'):j' q' m'=j q m\}
 \ll \frac{M e^{-2M/P}}{HP}
 (1+\log H)^2(1+\log P)^2(1+\log M)^2.
$$
Here $1\le q\le 2P$. The number of representations is bounded by the ordered ternary divisor function $d_3(jqm)\le d_3(j)d_3(q)d_3(m)$, by prime factorization. The estimate $\sum_{a\le Z}d_3(a)\ll Z(1+\log Z)^2$ follows by summing first over two divisors. Sum the square roots over dyadic $M$, using geometric decay below $P$ and exponential decay above, and include the negative indices. This proves (4).

## 3. Large and small frequency boxes

Take $X=2^k$ and fix $C>d+10$. For $H\ge k^C$, the probability that the average in (4) exceeds four is $O(k^{6-C})$. There are $O_d(k^{d+1})$ choices of boxes with all $H_j\le X$ and time scales $P\le X$. By Borel–Cantelli, almost surely all such large boxes and scales satisfy the bound four for every sufficiently large $k$. By (3), averaging over one large box and using Cauchy–Schwarz gives
$$
 \frac1{|\mathcal H|}\sum_{h\in\mathcal H}\sup_{N<X,\lambda}
 \left|\sum_{n=1}^N e(n^2 h\cdot\alpha+\lambda n)\right|\ll \sqrt X .
$$
For each small box the left side has $L^2(d\alpha)$ norm $O(\sqrt X)$ by (3), since $h\cdot\alpha$ is uniform for each nonzero integer vector. There are $O_d((1+\log k)^d)$ small boxes. The probability that the sum of their averages exceeds $\sqrt X k^d$ is thus $O_d((1+\log k)^{2d}/k^{2d})$, summable over $k$.

Finally apply the Erdős–Turán–Koksma inequality with cutoff $X$ for $X/2\le N<X$. Its coefficients $1/\prod_j\max(1,|h_j|)$ are bounded by $1/|\mathcal H|$ on the corresponding boxes. The lower coefficients only introduce a constant phase and a choice of $\lambda$. Summation over $O_d(k^d)$ large boxes and the preceding small-box estimate give (1).
