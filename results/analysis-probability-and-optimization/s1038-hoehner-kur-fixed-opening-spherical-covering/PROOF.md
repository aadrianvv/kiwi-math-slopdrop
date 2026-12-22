# Exact variance and Gaussian law for fixed-opening random partial sphere covering

[Hoehner–Kur, DCG 65 (2021), §4 p. 8](https://arxiv.org/pdf/1801.00167#page=8), question (1), ask for the variance or sharp concentration of the measure covered by independent equal caps, and give upper and lower bounds with different exponential bases at $N\ge C^d$. [Hoehner–Thäle, arXiv:2604.07711, Theorem 1](https://arxiv.org/abs/2604.07711), establish a standardized CLT for $1/N$-caps when $d\le c_0\log N$ for a sufficiently small fixed $c_0$, relying on the earlier variance lower bound. We give an exact variance equivalent and deterministic-normalized CLT for *every* fixed exponential rate $\log N/d\to \ell\in(0,\infty)$, and for all fixed expected total cap masses. This addresses question (1) in the fixed-opening regime; we do not claim their deterministic Conjecture 4.2, one-sided concentration Question 4.3, or aperture endpoints.

**Theorem.** On $S^{d-1}$, the unit sphere of $\mathbb R^d$ with probability area $\sigma$, take $M_d$ independent uniformly centered caps of angular radius $\theta_d$ and area $p_d$. Assume $a_d=\cos\theta_d$ stays in a compact subinterval of $(0,1)$ as $d\to\infty$ and $M_d p_d\to\alpha\in(0,\infty)$. Let $V_d$ be the covered fraction, set
$$
s_d=\frac{\sqrt{1+8a_d^2}-1}{2},\qquad
B(s)=\frac{2\sqrt{1-s^2}}{s+2},\qquad
A(s)=\frac{(1+s)^2(s+2)}{4\pi s\sqrt{1-s^2}\sqrt{1+2s}} .
$$
Then
$$
\operatorname{Var}(V_d)\sim
\frac{\alpha^2 e^{-2\alpha} A(s_d)}{d}\,B(s_d)^d.
\tag{1}
$$
With this deterministic equivalent as the variance normalization, $V_d-\mathbb EV_d$ converges after scaling to the standard normal, where $\mathbb EV_d=1-(1-p_d)^{M_d}$ exactly. All aperture-dependent factors in (1) are evaluated at the actual $a_d$, not just its limit. In the original equal-area $p_d=1/N_d$ setting, $\log N_d/d\to\ell\in(0,\infty)$ forces $a_d^2\to1-e^{-2\ell}$ by the cap law, and choosing $M_d=\lceil\alpha N_d\rceil$ applies.

## 1. Corner Laplace formula for the intersection of two caps

Suppress subscript $d$ on $a,p$. For two unit vectors with scalar product $x$ write $I_d(x)$ for the intersection area of their caps. The density of the scalar product of two independent uniform vectors is
$$
f_d(x)=\frac{\Gamma(d/2)}{\sqrt\pi\,\Gamma((d-1)/2)}(1-x^2)^{(d-3)/2},
\qquad -1<x<1,
\tag{2}
$$
and integration of the same coordinate density above $a$ gives, uniformly on the stated compact range,
$$
p\sim\frac{(1-a^2)^{(d-1)/2}}{a\sqrt{2\pi d}} .
\tag{3}
$$
For example $u=a+v/d$ gives the exponential integrand $\exp(-av/(1-a^2))$ after factoring out the value of the density at $a$; dominated convergence follows by $\log(1-z)\le-z$, uniformly since $a$ stays in the compact range.

The two orthonormal directions given by the sum and the difference of the cap normals have coordinate pair $(u,v)$ of density $(d-2)(1-u^2-v^2)^{(d-4)/2}/(2\pi)$ on the unit disk. The intersection condition is
$$
u\ge b+k|v|,\qquad
b=a\sqrt{\frac{2}{1+x}},\quad k=\sqrt{\frac{1-x}{1+x}}.
$$
It is null when $x\le2a^2-1$. Otherwise, on every compact subregion of $2a^2-1<x<1$ with $a$ in our compact range, set $u=b+U/d$, $v=Z/d$. After extracting $(1-b^2)^{(d-4)/2}$ the rescaled integrand tends to $\exp(-bU/(1-b^2))$ on $U\ge k|Z|$. The limiting integral is $2(1-b^2)^2/(kb^2)$, from integrating the $Z$ width $2U/k$. Uniform domination follows by the same logarithmic inequality, giving $Ce^{-cU}$ on a cone of $Z$-width at most $CU$. Consequently
$$
I_d(x)\sim \frac{(1-b^2)^{d/2}}{\pi d\, k b^2} .
\tag{4}
$$
A bound valid even toward the endpoints is $I_d(x)\le C\sqrt d\,(1-b^2)^{(d-3)/2}$, by dropping the $|v|$ restriction and using the single-coordinate density above $b$.

Set $c=2a^2$ and $F_r(x)=\tfrac12\log(1-x^2)+\tfrac r2\log(1-c/(1+x))$ on $(c-1,1)$. The global bound and (2) give an integrand bound $C_r d^{(r+1)/2}\exp((d-3)F_r(x))$ for $\mathbb E I_d(x)^r$. For $r=2$, the log derivative is
$$
F_2'(x)=\frac{c-x-x^2}{(1-x)(1+x)(1+x-c)} .
$$
It vanishes only at the positive $s$ with $s(1+s)=c$ in the admissible interval (the other root is below $-1$). The maximum lies uniformly in the smooth interior for our aperture range, $F_2''(s)=-(1+2s)/(1-s^2)^2$, and $b^2=s$ at this optimum. The global bound removes the complement of any fixed saddle neighborhood at an exponential cost, uniformly in $a$. Let $Q=(1-s)\sqrt{1-s^2}=\exp(F_2(s))$. Ordinary Laplace integration of (4) squared times (2) then yields
$$
\mathbb E I_d(x)^2\sim
\frac{1+s}{\pi^2 d^2 s^2(1-s)\sqrt{1-s^2}\sqrt{1+2s}}\, Q^d.
\tag{5}
$$
In detail the Gaussian saddle factor $\sqrt{2\pi/(d|F_2''(s)|)}$ cancels the leading $\sqrt{d/(2\pi)}$ of (2). The remaining multiplier of $d^{-2} Q^d$ is $(1-s^2)^{-3/2}/(\pi^2 b^4 k^2\sqrt{|F_2''(s)|})$, with $k^2=(1-s)/(1+s)$.

Two exponential comparisons are crucial. First, $p^4/\mathbb E I_d^2\to0$ exponentially: since $1-a^2=(1-s)(s+2)/2$,
$$
\frac{Q}{(1-a^2)^2}=\frac{4}{(s+2)^2}\sqrt{\frac{1+s}{1-s}}>1
$$
for $s>0$ (the ratio is 1 at 0 and its log derivative is $1/(1-s^2)-2/(s+2)>0$). Second, $\mathbb E I_d^3/(p\,\mathbb E I_d^2)\to0$ exponentially. Indeed $\exp(F_3(x))/\sqrt{1-a^2}=\exp(F_2(x))\sqrt{(1-b^2)/(1-a^2)}$. On $x\le1-\delta$ the extra factor is uniformly below one, whereas for $x>1-\delta$, $\exp(F_2(x))\le\sqrt{2\delta}$, uniformly less than half $Q$ after fixing $\delta$ small. The global bound preceding (5) now proves the second claim. Both gaps hold uniformly away from the aperture endpoints.

## 2. Variance and the dominant pair component

Write $M=M_d$ and $K(x,y)=I_d(\langle x,y\rangle)-p^2$. By Fubini $\int I_d(\langle x,y\rangle)\,d\sigma(y)=p^2$ for every $x$. Put $h_2=\iint K^2\,d\sigma\,d\sigma=\mathbb E I_d^2-p^4\sim\mathbb E I_d^2$. The exact variance identity, integrating the covariance of uncovered indicators at two probe directions, is
$$
\operatorname{Var}(V_d)=\mathbb E_x\left[(1-2p+I_d(x))^M-(1-p)^{2M}\right].
$$
Expand at $(1-p)^2$ in $I_d(x)-p^2$. The linear part vanishes and the remainder is at most $C M^3(\mathbb E I_d^3+p^6)$, because both expansion arguments lie in $[0,1]$. Since $Mp\to\alpha$ and the two exponential comparisons hold,
$$
\operatorname{Var}(V_d)\sim \binom M2(1-p)^{2M-4}h_2
\sim \frac{\alpha^2e^{-2\alpha}}{2p^2}\mathbb E I_d^2.
\tag{6}
$$
Inserting (3) and (5) proves (1); in the prefactor one uses $a^2=s(1+s)/2$ and $1-a^2=(1-s)(s+2)/2$, and the exponential base is $Q/(1-a^2)=B(s)$.

Let $X_1,\dots,X_M$ be the random cap centers and let $\zeta_i(z)=\mathbf1_{\{\langle X_i,z\rangle\ge a\}}-p$. Expand the uncovered fraction $\int\prod_i[(1-p)-\zeta_i(z)]\,d\sigma(z)$ as a sum over subsets. Each subset kernel $\int\prod_{i\in S}\zeta_i(z)\,d\sigma(z)$ is centered in each coordinate, so kernels for distinct subsets are orthogonal. Singleton kernels vanish identically because every cap has area $p$. A pair kernel is exactly $K(X_i,X_j)$. Thus the second-order component of the centered uncovered fraction is $(1-p)^{M-2}\sum_{i<j}K(X_i,X_j)$, with variance equal to the first expression in (6). All higher components have negligible total variance by (6), and their ratio to the pair variance in fact vanishes exponentially by the two comparisons.

## 3. Martingale CLT for the pair term

Let $\mathcal A$ be the integral operator with kernel $K$, and $\mathcal T$ the operator with kernel $\mathbf1_{\{\langle x,y\rangle\ge a\}}$. Then $\mathcal A=\mathcal T^2-p^2\Pi$, with $\Pi$ the constants projection. Row and column integrals of the nonnegative symmetric kernel of $\mathcal T$ are $p$, so $\|\mathcal T\|\le p$ by Schur's test and $\|\mathcal A\|\le p^2$ (it vanishes on constants). Also $\|\mathcal A\|_{\mathrm{HS}}^2=h_2$ and
$$
\|\mathcal A^2\|_{\mathrm{HS}}^2\le p^4 h_2=o(h_2^2).
\tag{7}
$$
The row squared norms $\int K(x,y)^2\,d\sigma(y)$ equal $h_2$ for every $x$ by rotations. Write $D_i=\sum_{j<i}K(X_i,X_j)$, martingale differences for the revealed points. With $G$ the kernel of $\mathcal A^2$, the sum of conditional variances is
$$
\binom M2 h_2 +2\sum_{j<k}(M-k)G(X_j,X_k).
$$
Here $G$ is degenerate, so distinct edges in the sum are uncorrelated, even if they share one endpoint. Its fluctuation variance is at most $C M^4\|\mathcal A^2\|_{\mathrm{HS}}^2$. By (7), the sum of conditional variances divided by $\binom M2 h_2$ converges to 1 in $L^2$. Conditional on $X_i$, the summands of $D_i$ are independent centered variables with common variance $h_2$ and common fourth moment $\mathbb EK(X_1,X_2)^4$ by rotations. Therefore
$$
\frac{\sum_i\mathbb E D_i^4}{(\binom M2 h_2)^2}
\le C\left(\frac{\mathbb EK^4}{M^2h_2^2}+\frac1M\right)
\le C\left(\frac{p^2}{M^2 h_2}+\frac1M\right)\longrightarrow0.
$$
We used $|K|\le p$ and $p^4/h_2\to0$ together with $Mp\to\alpha$. This supplies the conditional Lindeberg condition in probability. The [standard martingale CLT, Hall–Heyde Corollary 3.1](https://www.stat.yale.edu/~mjk56/MartingaleLimitTheoryAndItsApplication.pdf#page=67) now gives a standard Gaussian after normalizing the pair term by its standard deviation. Slutsky with the $L^2$-negligible remainder and (6) proves the stated CLT (changing from uncovered to covered reverses a centered Gaussian's sign). The fixed number of caps is important: an unconstrained Poisson count introduces a first-order fluctuation in the total cap mass, and this result does not assume that ensemble.