# Veech’s problem on vanishing Riemann sums

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r286.md)

Write $\mathbb T=\mathbb R/\mathbb Z$ and let $R_0$ consist of the even continuous real functions on $\mathbb T$ satisfying

$$
\sum_{a=1}^q f(a/q)=0 \qquad(q=1,2,\ldots).
$$

In particular $f(0)=0$ and $\int_{\mathbb T} f=0$. Veech asked whether, for each $0<\alpha<1/2$, there is a nonzero such function in $\operatorname{Lip}(\alpha)$ [1, Problem 74; 2, Problem 20]. In 2018 [3] the question was recorded as open even for a single positive exponent. We give an unconditional affirmative answer with **one function for all the exponents**.

**Theorem.** For every smooth even real mean-zero $g$ on $\mathbb T$ and every $0<\lambda\le 1/100$ there exists $f_\lambda\in R_0$ such that

$$
f_\lambda\in \bigcap_{0<\alpha<1/2} C^\alpha(\mathbb T),\qquad
|\widehat f_\lambda(n)-\widehat g(n)|
\le C_{g,\varepsilon}\lambda^{\varepsilon/2}|n|^{-1+\varepsilon}
\quad(n\ne 0,\ 0<\varepsilon<1).
\tag{1}
$$

Here $C^\alpha$ denotes the usual Hölder class. Taking $g(x)=\cos(2\pi x)$ and $\lambda$ small ensures that $\widehat f_\lambda(1)\ne0$. More generally the indicated subspace of $R_0$ is dense in the even real mean-zero subspace of $H^s(\mathbb T)$ for every $s<1/2$: use (1) with $\varepsilon<1/2-s$, then the density of trigonometric polynomials.

The idea is to correct the sum over reduced fractions of each denominator using translates of a common mean-zero bump. On a given dyadic scale all supports are disjoint. Making their widths just a little smaller than the square of the reciprocal denominator also delays the effect on future sums. The delay absorbs the arithmetic losses in estimating those sums.

## 1. Corrections at reduced fractions

Let $U_q=\{a/q\bmod 1:1\le a\le q,\ (a,q)=1\}$, so $U_1=\{0\}$, and write $S_q(F)=\sum_{x\in U_q}F(x)$. It suffices to make every $S_q$ vanish, since a full grid is the disjoint union of $U_d$ over $d\mid q$.

Choose an even real smooth $\psi$ compactly supported in $(-1,1)$, with $\psi(0)=1$ and $\int_{\mathbb R}\psi=0$. For example, take twice an even bump of value 1 at zero minus its dilation to twice the width, with both supports in $(-1,1)$. Put

$$
L(d)=\sqrt{\log\log(e^e d)},\qquad
h_d=\lambda d^{-2}\exp(-\log d/L(d)).
$$

Let $\Psi_h$ be the periodization of $\psi(x/h)$, and set

$$
B_d(x)=\sum_{u\in U_d}\Psi_{h_d}(x-u).
$$

These blocks are even and have zero mean. Distinct reduced fractions of denominators $q,d$ have circular distance at least $1/(qd)$. Thus $B_d=1$ on $U_d$ and $B_d=0$ on $U_q$ for $q<d$. Define recursively

$$
c_q=-\frac{S_q(g)+\sum_{d<q} c_d S_q(B_d)}{\varphi(q)},\qquad
f_\lambda=g+\sum_{q\ge1} c_q B_q,
\tag{2}
$$

where $\varphi(q)=|U_q|$. Once uniform convergence is proved, these identities give $f_\lambda\in R_0$.

## 2. Two bounds for the interaction

Let $\tau(q)$ be the number of positive divisors of $q$. We claim

$$
|S_q(g)|\ll_g \tau(q),\qquad
|S_q(B_d)|\ll_\psi \tau(q)\tau(d)\gcd(q,d).
\tag{3}
$$

Indeed for a periodic mean-zero function $F$ of bounded variation,

$$
\left|\sum_{j=1}^m F(j/m)\right|\le \operatorname{Var}(F)
$$

by comparison to the integral on each grid interval. Apply Möbius inversion to the full grids for the first bound of (3). For the second, apply that inversion on both grids. For divisors $a\mid q$ and $b\mid d$, the full double sum of $\Psi_{h_d}(j/a-k/b)$ over $1\le j\le a,\ 1\le k\le b$ is $\gcd(a,b)$ times its sum on the grid of order $\operatorname{lcm}(a,b)$, by the homomorphism taking the difference of the two arguments. This is bounded in absolute value by $\gcd(q,d)\operatorname{Var}(\psi)$, uniformly in the width, proving (3).

In addition, for $d<q$, a nonzero $S_q(B_d)$ requires $1/(qd)\le h_d$. Thus $q\ge d^{1+1/L(d)}$; as $L(d)\le L(q)$, only indices

$$
d\le X_q=q^{1-1/(1+L(q))}
\tag{4}
$$

can occur in (2). The bound is uniform for our entire range of $\lambda$.

## 3. Size of the corrections

For every $0<\epsilon<1$ we have

$$
|c_q|\le K_\epsilon q^{-1+\epsilon}
\tag{5}
$$

with $K_\epsilon$ independent of $\lambda$. To prove this by induction, note that for $X\ge1$,

$$
\sum_{d\le X} d^{-1+\epsilon}\gcd(d,q)
\le \sum_{a\mid q}a\sum_{m\le X/a}(am)^{-1+\epsilon}
\ll_\epsilon \tau(q) X^\epsilon.
\tag{6}
$$

Write $D(q)=\max_{d\le q}\tau(d)$. We use the elementary estimates

$$
q/\varphi(q)\le \tau(q),\qquad
D(q)\le \exp\big(O(\log q/\log\log q)\big)\quad(q\to\infty).
$$

For the second, split the prime factors of $d\le q$ at $\sqrt{\log q}$. Smaller primes contribute at most $(1+\log_2 q)^{\sqrt{\log q}}$ to $\tau(d)$, and the total multiplicity of larger primes is at most $2\log q/\log\log q$, with $a+1\le 2^a$ for each exponent $a$.

Assuming (5) at all earlier indices with $K_\epsilon\ge1$, (2)–(4) and (6) give

$$
|c_q|\ll_{g,\psi,\epsilon}
K_\epsilon q^{-1} D(q)^4 X_q^\epsilon .
$$

Since $\log\big(D(q)^4(X_q/q)^\epsilon\big)\le O(\log q/\log\log q)-\epsilon\log q/(1+L(q))\to-\infty$, the bound implies (5) for all sufficiently large $q$, with a threshold independent of $K_\epsilon$ and $\lambda$. The finitely many initial coefficients are bounded uniformly by (2) and (3), so $K_\epsilon$ can be chosen to start the induction.

## 4. Hölder regularity and Fourier control

For a dyadic $Q$, let $F_Q=\sum_{Q\le d<2Q} c_dB_d$. All constituent bump supports are disjoint because different centers have distance at least $1/(4Q^2)$ and $h_d\le 1/(100Q^2)$. Also $h_d^{-1}\ll_{\lambda,\epsilon} Q^{2+\epsilon}$ on this range. Consequently

$$
\|F_Q\|_\infty\ll_\epsilon Q^{-1+\epsilon},
\qquad
\|F'_Q\|_\infty\ll_{\lambda,\epsilon} Q^{1+2\epsilon},
$$

where constants may also depend on $g,\psi$. The first bound applies equally to partial blocks, giving uniform convergence in (2). Interpolating the two increment bounds $2\|F_Q\|_\infty$ and $\|F'_Q\|_\infty |x-y|$ gives

$$
[F_Q]_{C^\alpha}\ll_{\lambda,\epsilon,\alpha}
Q^{-1+2\alpha+(1+\alpha)\epsilon}.
$$

For any $\alpha<1/2$ take $\epsilon$ so small that the exponent is negative and sum over dyadic $Q$. This proves the claimed simultaneous regularity.

For $n\ne0$, Fourier transformation gives

$$
\widehat B_d(n)=h_d\widehat\psi(nh_d)
\sum_{u\in U_d}e^{-2\pi inu}.
$$

By inversion on full grids the last sum equals $\sum_{a\mid(d,n)}a\mu(d/a)$, where $\mu$ is the Möbius function. For $\theta=\varepsilon/2$ we have

$$
h_d|\widehat\psi(nh_d)|
\ll_\varepsilon |n|^{-1+\theta}h_d^\theta
\le \lambda^\theta |n|^{-1+\theta}d^{-2\theta}.
$$

Use (5) with $\epsilon=\theta$. The remaining sum is bounded by

$$
\sum_{d\ge1} d^{-1-\theta}\sum_{a\mid(d,n)}a
=\zeta(1+\theta)\sum_{a\mid |n|}a^{-\theta}
\ll_\theta |n|^\theta.
$$

This proves (1). $\square$

## 5. Relation to the coboundary problem

Continuous nonzero examples without the positive Hölder requirement are classical [5]. Veech [4, Theorem 7.6] obtained a coboundary conclusion above exponent $1/2$ under vanishing of the grid sums of orders coprime to a given prime. His example (7.8) also shows failure of the coboundary conclusion in the continuous class. In fact the Hölder example here can violate that conclusion below $1/2$ for **every** integer dilation $p\ge2$ simultaneously, even with vanishing for all orders.

Choose $g(x)=\cos(2\pi x)$ in (1). Uniformly for $p\ge2$,

$$
\sum_{k\ge0}\widehat f_\lambda(p^k)=\tfrac12+O(\lambda^{1/4})
$$

by taking $\varepsilon=1/2$. For sufficiently small $\lambda$ this is nonzero. But if $f_\lambda(x)=G(px)-G(x)$ with $G\in L^1(\mathbb T)$, the partial sum through $k=K$ is $-\widehat G(p^K)$, tending to zero. This also distinguishes the construction from an argument relying on regularity of a particular Möbius series.

No assertion is made for the endpoint $\alpha=1/2$, or about the regularity of Veech’s special family of functions related to Dirichlet $L$-series.

## References

1. H. L. Montgomery, [Ten Lectures on the Interface Between Analytic Number Theory and Harmonic Analysis](https://public.websites.umich.edu/hlm/ten.html), CBMS 84, AMS, 1994, Appendix, Problem 74, p. 209.
2. H. L. Montgomery and U. M. A. Vorhauer, [Some Unsolved Problems in Harmonic Analysis as found in Analytic Number Theory](https://www.prometheus-us.com/asi/analysis2000/papers/montgomery_problems.pdf#page=4), Problem 20.
3. W. A. Veech, [Riemann sums and Möbius](https://link.springer.com/article/10.1007/s11854-018-0046-7), *J. Anal. Math.* **135** (2018), 413–436, abstract.
4. W. A. Veech, [Periodic points and invariant pseudomeasures for toral endomorphisms](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/5AF4A715A07BF8E0AC967645A282DA24/S0143385700003606a.pdf/periodic_points_and_invariant_pseudomeasures_for_toral_endomorphisms.pdf#page=18), *Ergodic Theory Dynam. Systems* **6** (1986), 449–473, §7.
5. J. H. Loxton and J. W. Sanders, [The kernel of a rule of approximate integration](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7DFC2523A6E0A15DBE2F411262605F42/S0334270000002356a.pdf/the-kernel-of-a-rule-of-approximate-integration.pdf#page=8), *J. Austral. Math. Soc. Ser. B* **21** (1980), 257–267, Theorem 1 and §3.
