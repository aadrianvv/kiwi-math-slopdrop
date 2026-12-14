# Two primes on an irrational line: small exceptional sets for Erdős problem 972

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

In [*Some recent advances and current problems in number theory*, Lectures on Modern Mathematics III (1965), pp. 196–244, at p. 210](https://users.renyi.hu/~p_erdos/1965-17.pdf#page=16), Erdős asked whether, for every irrational $\alpha>1$, infinitely many primes $p$ have $\lfloor\alpha p\rfloor$ prime. This is [Problem 972](https://www.erdosproblems.com/972). We give a quantitative metric result; it **does not resolve the question for every irrational**.

Write
$$
P_{\alpha,\beta}(x)=\#\{p\le x:p,\ \lfloor\alpha p+\beta\rfloor\ \text{both prime}\}.
$$
[Li and Pan](https://arxiv.org/abs/0803.1740) obtained a lower bound of $1$ on the limsup of $P_{\alpha,\beta}(x)(\log x)^2/x$ for each fixed $\beta$ and Lebesgue-almost every $\alpha>0$. [Harman's two-prime metric theorem](https://doi.org/10.1016/0022-314X(88)90112-6) treats even much thinner symmetric targets $|\alpha p-q|<\psi(p)$ for almost every slope. Here our focus is the dimension of the exceptional sets and the asymptotic simultaneously for all fixed shifts.

A related [December 2026 preprint](https://aixiv.online/abs/2612.01491) studies dimension for success along prescribed sparse denominator sequences. That is different from bounding the dimension of failure over all prime denominators considered here.

**Theorem.** Set $\theta=9/16$. The following hold unconditionally.

1. Outside a single set of positive slopes of Hausdorff dimension at most $\theta$, for **every** $\beta\in\mathbb R$,
$$
P_{\alpha,\beta}(x)\sim \frac{x}{(\log x)^2}.
$$
2. The set of $\alpha>0$ for which $P_{\alpha,\beta}$ is bounded for **some** $\beta\in\mathbb R$ has **packing** dimension at most $\theta$.

**Conditional refinement.** Assuming the Riemann hypothesis for the Riemann zeta function, both conclusions hold with $\theta=0$.

We prove the stronger local limit
$$
\frac1X\sum_{p,q\ \mathrm{prime}}(\log p)(\log q)
  \,\delta_{(p/X,\,q-\alpha p)}\ \longrightarrow\ du\,dz
\quad\text{vaguely on }(0,\infty)\times\mathbb R  \tag{1}
$$
outside the Hausdorff exceptional set in part 1. Here $\delta$ denotes a unit point mass.

## 1. A zero-density input

We use this section only for the unconditional result. Let $25/32<\sigma<4/5$ be fixed. Write $\rho=b+i\gamma$ for the nontrivial zeta zeros, counted with multiplicity. There is an $\eta>0$ depending on $\sigma$ such that with $T=X^{1+\eta}$,
$$
\sum_{\substack{|\gamma|\le 2T\\b\ge\sigma}} X^{-2(1-b)}
\ll_{\sigma,A}(\log X)^{-A} \qquad(A>0). \tag{2}
$$

Here are details on the strictness and uniformity of the density estimates used in (2). Write $N(s,U)$ for the number of zeros with $0<\gamma\le U$ and $b\ge s$. For fixed $s$ we use bounds
$$
N(s,U)\ll_{s,\epsilon} U^{A(s)(1-s)+\epsilon}\quad (\epsilon>0)
$$
with the following admissible exponents:

* On $[\sigma,4/5]$, $A(s)=9/(8(2s-1))<2$ by [Tao, Trudgian and Yang, *New exponent pairs, zero density estimates, and zero additive energy estimates: a systematic approach*, Theorem 51](https://arxiv.org/pdf/2501.16779#page=29).
* On $[4/5,1)$, $A(s)=9/(7s-1)<2$ by [Heath-Brown, *Zero Density Estimates for the Riemann Zeta-Function and Dirichlet L-Functions*, J. London Math. Soc. (2) 19 (1979), 221–232](https://academic.oup.com/jlms/article-abstract/s2-19/2/221/818249); see also [the proof of Theorem 11.18 in the Analytic Number Theory Exponent Database](https://teorth.github.io/expdb/blueprint/zero-density-chapter.html).

Near $1$ we need a uniform bound without an $\epsilon$-loss. We use [Bellotti, *Explicit zero density estimate near unity*](https://arxiv.org/abs/2311.05136):
$$
N(s,U)\ll U^{B(1-s)^{3/2}}(\log U)^C
$$
for absolute constants $B,C$ and $s$ sufficiently close to one. Choose a fixed $s_1\in(4/5,1)$ so close to one that this bound applies with $B\sqrt{1-s_1}\le1$.

Choose $0<\eta<1/4$ small enough that $(1+\eta)A(s)$ stays strictly below two, with a uniform gap, on $[\sigma,s_1]$. A finite subdivision into intervals $[s,s']$ with $(1+\eta)A(s)(1-s)<2(1-s')$ is then possible. Each interval costs at most $2N(s,2T)X^{-2(1-s')}\ll X^{-c}$ for some $c>0$, taking the fixed $\epsilon$ sufficiently small. In $[s_1,1)$ use mesh at most $1/\log X$ with $O(\log X)$ intervals. Each interval with left endpoint $s$ costs
$$
\ll (\log X)^C X^{-(1-\eta)(1-s)} .
$$
By the [Vinogradov–Korobov zero-free region](https://arxiv.org/abs/2212.06867), any interval containing such a zero has $(1-s)\log X\gg(\log X/\log\log X)^{1/3}$. Thus the total is smaller than every inverse power of $\log X$. This proves (2).

## 2. Smoothed prime polynomials

For $f\in C_c^\infty(0,\infty)$ put
$$
L_f(t)=\frac1X\sum_p(\log p) f(p/X)(p/X)^{it},\quad
M_f(s)=\int_0^\infty f(u)u^{s-1}\,du,\quad \Phi_f(t)=M_f(1+it).
$$
All constants in what follows may depend on the fixed test functions and $\sigma$. On $|t|\le T$ there is a decomposition
$$
L_f=\Phi_f+H_f+R_f,\qquad
\|H_f\|_{L^2[-T,T]}\ll_A(\log X)^{-A}\ \ (A>0),\qquad
\|R_f\|_{\infty}\ll X^{\sigma-1}(\log X)^2. \tag{3}
$$
Under RH take $\sigma=1/2$, $\eta=1/8$ and $H_f=0$.

Indeed, the classical smoothed explicit formula is
$$
L_f(t)=\Phi_f(t)-\sum_\rho X^{\rho-1}M_f(\rho+it)
+O(X^{-1/2}(\log X)^2),\qquad |t|\le T.
$$
For clarity, including prime powers with von Mangoldt weights costs $O(X^{-1/2}(\log X)^2)$ by direct counting. The resulting sum is the integral of $-(\zeta'/\zeta)(s)X^{s-1}M_f(s+it)$ on $\Re s=2$, with measure $ds/(2\pi i)$. Shift to $\Re s=-1/2$: the pole at one and the nontrivial zeros give the displayed terms. The remaining integral is $O(X^{-3/2}\log(2+|t|))$ by the functional equation and rapid vertical decay of $M_f$. The shift uses the standard good heights avoiding zero ordinates by $\gg1/\log U$ in each $[U,U+1]$, where $\zeta'/\zeta\ll\log^2 U$ on the horizontal segment by the local partial fraction formula. These bounds follow from the classical local count $O(\log(2+U))$ for zeros in a unit interval and the logarithmic derivative formula.

Take $H_f$ to be the negative of the zero sum restricted to (2), and zero under RH. Uniformly for $0\le b\le1$ one has $M_f(b+i\tau)\ll_D(1+|\tau|)^{-D}$ for any fixed $D$. By the local zero count,
$$
\sum_{|\gamma|\le2T}(1+|t+\gamma|)^{-2}\ll\log X
\qquad(|t|\le T).
$$
Cauchy–Schwarz with these weights followed by integration gives
$$
\|H_f\|_2^2\ll (\log X)\sum_{\substack{|\gamma|\le2T\\b\ge\sigma}}
  X^{-2(1-b)}
$$
in the unconditional case. The other zeros up to height $2T$ contribute pointwise $O(X^{\sigma-1}\log X)$ in either case. The tail beyond height $2T$ is negligible by rapid decay. This proves (3).

We will also use
$$
\int_\mathbb R |L_f(t)|^2 (1+|t|/X)^{-2}\,dt\ll(\log X)^2. \tag{4}
$$
For example, majorize the weight by a constant times $(1+(t/X)^2)^{-1}$. Upon expansion, each pair $p,q\asymp X$ has kernel $\pi X e^{-X|\log(p/q)|}\ll X e^{-c|p-q|}$. Summing even over all integers in the support proves (4). It follows by (3) and rapid decay of $\Phi_f$ that $R_f$, extended by zero off $[-T,T]$, obeys the same estimate.

## 3. Counting exceptional cells

Let $f,g\in C_c^\infty(0,\infty)$ and $\psi\in C_c^\infty(\mathbb R)$ be fixed. For $y\in\mathbb R$ put
$$
F_X(y)=\frac1X\sum_{p,q}(\log p)(\log q)
 f(p/X)g(q/X)\psi\big(X(y-\log(q/p))\big).
$$
A sum over $p,q$ is always over primes. For every fixed $\varepsilon>0$, the set of $y$ for which
$$
\left| F_X(y)-\left(\int_{\mathbb R}\psi\right)
 \int_0^\infty f(u)g(ue^y)ue^y\,du\right|>\varepsilon     \tag{5}
$$
is covered, for all large $X$, by
$$
O_{\varepsilon,f,g,\psi,\sigma}\big(X^{2\sigma-1}(\log X)^6\big)
\quad\text{intervals of length }1/X. \tag{6}
$$

With $\widehat\psi(t)=\int\psi(y)e^{-ity}\,dy$, the Fourier transform of $F_X$ is
$$
\widehat\psi(t/X)L_f(t)L_g(-t).
$$
The term $\widehat\psi(t/X)\Phi_f(t)\Phi_g(-t)$ transforms back to
$$
\int_\mathbb R X\psi(X(y-z))
 \left(\int_0^\infty f(u)g(ue^z)ue^z\,du\right) dz,
$$
which converges uniformly to the main term in (5) by smoothness and compact support.

In the difference of the two Fourier transforms the range $|t|>T$ is negligible in $L^1$, since $L_f,L_g=O(1)$ and $\widehat\psi$ decreases rapidly. On $|t|\le T$ expand by (3). Every term containing an $H$ has $L^1$ norm $o(1)$ by Cauchy–Schwarz, (3), (4) and rapid decay of $\widehat\psi(t/X)$ on the scale $X$. Each mixed $R,\Phi$ term is also $o(1)$ in $L^1$ by the supremum bound on $R$ and integrability of $\Phi$. All these terms therefore give uniform $o(1)$ errors in physical space. It remains to control the inverse transform $D_X$ of
$$
\widehat\psi(t/X) R_f(t)R_g(-t),
$$
using zero extensions. Plancherel, (3) on the first factor $R_f$, and (4) for $R_g$ give
$$
\|D_X\|_2^2+X^{-2}\|D'_X\|_2^2
\ll X^{2\sigma-2}(\log X)^6 .
$$
Here $(1+(t/X)^2)|\widehat\psi(t/X)|^2\ll(1+|t|/X)^{-2}$. On an interval $J$ of length $1/X$ the fundamental theorem of calculus and Cauchy–Schwarz yield
$$
\sup_J |D_X|^2
\ll X\int_J |D_X|^2+X^{-1}\int_J |D'_X|^2.
$$
Partition the line into such cells. For large $X$ each cell meeting (5) has supremum of $|D_X|$ at least $\varepsilon/2$. Summing proves (6).

## 4. Simultaneous local limit

Take $X=2^n$. For each fixed test triple the limsup set in (5) has Hausdorff dimension at most $2\sigma-1$, by summing the $s$-costs of (6) for $s>2\sigma-1$. This holds simultaneously for any countable family of triples and all positive rational $\varepsilon$. Unconditionally we take a sequence $\sigma\downarrow25/32$; under RH use $\sigma=1/2$. Thus the set of nonconvergence has Hausdorff dimension at most $\theta$, both in $y$ and locally in $\alpha=e^y$.

To detail the countable-family argument, exhaust the slope range by $[1/m,m]$, $m\ge2$ an integer. In $(u,r)\in(0,\infty)\times\mathbb R$, exhaust by compact rectangles $[1/j,j]\times[-j,j]$ for integers $j\ge2$. Use countable uniformly dense systems of smooth compactly supported functions in both variables on these rectangles, allowing support in the next larger rectangle. More precisely, take countable families approximating every continuous function supported in the corresponding one-dimensional intervals, uniformly on the whole line and with support in the next larger intervals. Include smooth bump functions nonnegative everywhere and at least one on each designated interval. Take all tensor products $f(u)\psi(r)$ of the resulting families. For each such $f$ supported in $[1/(j+1),j+1]$ and each $m$ choose a smooth cutoff $g$ identically one on $[1/(2m(j+1)),2m(j+1)]$ with compact support in $(0,\infty)$.

Set $r=X(\log\alpha-\log(q/p))$. On each fixed test support the cutoff is redundant for large $X$, since $q/X=\alpha (p/X)e^{-r/X}$. The formula in (5) thus gives convergence of
$$
\frac1X\sum_{p,q}(\log p)(\log q)\,\delta_{(p/X,r)}
\quad\text{to}\quad \alpha u\,du\,dr
$$
against the countable tensor tests, off the single exceptional set above. Products of bumps give uniformly bounded mass on each compact rectangle. Approximation by finite sums of tensor products (and then by the countable systems) gives vague convergence.

The change of variables
$$
z=q-\alpha p=\alpha u X(e^{-r/X}-1)
$$
converges on compact sets to $z=-\alpha u r$. The inverse images of a fixed compact test support in $(u,z)$ lie in a fixed compact rectangle in $(u,r)$ for large $X$, by $r=-X\log(1+z/(\alpha u X))$. Uniform convergence there and the local mass bounds therefore give (1), since the limiting Jacobian in absolute value is $\alpha u$.

Finally (1) holds for all real $X\to\infty$: write $X=\lambda 2^n$ with $1\le\lambda<2$. The new test on the dyadic measure is $\lambda^{-1}h(u/\lambda,z)$ for a fixed compactly supported continuous $h$. This family has common compact support, is compact in uniform norm after including $\lambda=2$, and has constant Lebesgue integral. Uniform convergence of the integrals follows by a finite net and the local mass bounds.

Taking the rectangle $(1,2]\times(\beta-1,\beta]$ in (1), whose boundary has Lebesgue measure zero, gives
$$
P_{\alpha,\beta}(2X)-P_{\alpha,\beta}(X)\sim X/(\log X)^2
$$
since $q=\lfloor\alpha p+\beta\rfloor$ there and both logarithms are $\log X+O_{\alpha,\beta}(1)$. The limiting measure works for every fixed $\beta$ at once. Dyadically summing this relation gives part 1: the terms down to $\sqrt x$ are dominated after normalization by a constant times the geometric weights and each fixed-index term has its expected limit; the remaining primes number at most $O(\sqrt x)$.

## 5. Packing dimension for eventual failure

Fix rational numbers $a<b$ and consider the rectangle $(1,2)\times(a,b)$. We need an exceptional-cell bound at a *fixed* tolerance for missing this rectangle. It follows directly from (5)–(6), as follows.

For any $\alpha_0>0$ choose $u_0\in(1,2)$ and $r_0$ with $-\alpha_0 u_0 r_0\in(a,b)$. By continuity there are bounded open intervals $U\ni u_0$, $V\ni r_0$, $W\ni\alpha_0$, with closures compact in their respective domains, such that $\overline U\subset(1,2)$ and $-\alpha u r\in(a,b)$ throughout $\overline U\times\overline V\times\overline W$. Use fixed nonzero nonnegative smooth $f,\psi$ supported in $U,V$ and $g$ as above for a compact slope range containing $\overline W$. For large $X$, a nonzero summand in $F_X(\log\alpha)$ forces $p/X\in(1,2)$ and $q-\alpha p\in(a,b)$ for every $\alpha\in W$. The main term in (5) is bounded below by a positive constant on $W$. Therefore the slopes there with no such pair at scale $X$ satisfy (5) with fixed $\varepsilon>0$. By (6), and Lipschitz continuity of exponentiation on the compact log-slope range, they are covered by $O(X^{2\sigma-1}(\log X)^6)$ intervals of length $O(1/X)$.

For each fixed $n_0$, the slopes in $W$ with no such pair for **every** $X=2^n$, $n\ge n_0$, thus have upper box dimension at most $2\sigma-1$. The covers at all sufficiently fine dyadic scales suffice for upper box dimension. The intervals $W$ can be reduced to a countable subcover of $(0,\infty)$. If $P_{\alpha,\beta}$ is bounded for some $\beta$, choose rationals $a<b$ strictly between $\beta-1$ and $\beta$. Such a slope must miss the indicated rectangle at all sufficiently large dyadic scales. Taking the countable union over $a,b,W,n_0$, and using countable stability of packing dimension and its upper bound by upper box dimension on bounded sets, proves part 2 with bound $2\sigma-1$. As before, let $\sigma\downarrow25/32$ or use $\sigma=1/2$ under RH.

**Companion:** [Separated inputs](SEPARATED-INPUTS.md).
