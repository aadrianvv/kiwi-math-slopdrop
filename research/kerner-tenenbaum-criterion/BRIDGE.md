# The empirical bridge of divisor multiples and the sharp square-root discrepancy

Research draft, 14 December 2026. Companion to *The microscopic divisor-multiple process: a Poisson cluster law*, pending independent review. We use the [companion’s prime-box estimate (9)](CLUSTER.md#3-a-simultaneous-equidistribution-estimate), not any conjectural independence hypothesis.

## 1. Statement

G. Tenenbaum, [*Uniform distribution on divisors and Behrend sequences*, L'Enseignement Mathématique 42 (1996), 153–197, author PDF p. 22, paragraph after Corollary 8](https://tenenb.perso.math.cnrs.fr/PPP/Udd%2BBehrend.pdf#page=22), suggests a square-root upper exponent in logarithmic density for the discrepancy of $\theta d\bmod 1$, $d\mid n$, outside a Hausdorff-dimension-zero set of $\theta$. He notes that an almost-everywhere result for Lebesgue measure already follows by variance. We obtain the dimension-zero form, in natural density, with a limiting law for the full process.

Let $\theta$ be any irrational with continued-fraction denominators satisfying
$$
\log\log q_{j+1}=o(\log q_j).
\tag{H}
$$
The excluded set has Hausdorff dimension zero: all irrational exceptions are Liouville, since along a subsequence $q_{j+1}\ge\exp(q_j^c)$ for some $c>0$. On each bounded interval, covering by intervals of radius $q^{-A}$ about rationals with denominator $q\ge Q$ costs $O(\sum_{q\ge Q}q^{1-As})$ in dimension $s>0$ for any fixed $A>2/s$.

Sample $n$ uniformly from the positive integers up to $N$. Put $\tau=\tau(n)$, $F_z(u)=1_{\{\{u\}\le z\}}-z$ and
$$
B_n(z)=\frac1{\sqrt{\tau}}\sum_{d\mid n}F_z(\theta d),\qquad 0\le z\le1.
$$
Let $V_p$ be independent with $\Pr(V_p\ge a)=p^{-a}$ for nonnegative integers $a$. Write
$$
R_V(l)=\prod_{p^a\parallel l}\left(1-\frac{a}{V_p+1}\right)_+,\qquad
C(s,t)=\min(s,t)-st .
$$

**Theorem.** In distribution, $B_n$ converges to a continuous bridge $G_V$ which conditional on $V$ is centered Gaussian of covariance
$$
\boxed{\displaystyle
K_V(s,t)=\sum_{\substack{u,v\ge1\\(u,v)=1}}
 \frac{R_V(uv)}{uv}\, C(\{vs\},\{ut\}) .}
\tag{1}
$$
One can use the Skorokhod space $D[0,1]$; the proof gives uniform approximation in probability by continuous interpolations converging in the uniform topology. In particular for the unnormalized interval discrepancy,
$$
\frac{\Delta(n;d\mapsto\theta d)}{\sqrt{\tau(n)}}
\ \Longrightarrow\ \sup G_V-\inf G_V.
\tag{2}
$$
The limiting range is finite and strictly positive almost surely. Thus the discrepancy is $\tau(n)^{1/2+o(1)}$ in natural density. This is generally **not** an ordinary Brownian bridge: the covariance terms from nontrivial small-prime ratios survive.

## 2. Prime boxes and moment comparison

We recall precisely which results from the companion we need. Write $X=\log N$, $t_0=\log X$ and choose a core cutoff $Z=X^B$ as there, first taking $B$ sufficiently large for each finite moment order, then letting $B=B(N)$ increase slowly by diagonalization. In the normalized model of its §§1–2 the core integer $c$ contains the prime powers from $p\le Z$ and there are $k$ ordered prime labels above $Z$. There is total variation error $o(1)$ for probabilities compared to the actual integer with randomly ordered large factors. Use the formal divisor count $\tau=\tau(c)2^k$ and formal divisors $aM_S$, $a\mid c$, where $M_S$ is the product over a subset $S$ of the $k$ labels. Repeats are negligible for probability transfer. We additionally restrict the model to
$$
0.9t_0\le k\le1.1t_0,\qquad
\#\{i:p_i>\exp(X^{1/20})\}\ge0.8t_0 .
\tag{3}
$$
These restrictions cost $o(1)$ by the same prime-count variance estimates, so the normalization tends to one. The other core bounds in (4) there, in particular $\tau(c)\le e^{\sqrt{t_0}}$, remain in force. A subset is eligible if it has at least two labels and contains some prime above $\exp(X^{1/20})$. The total number of terms from ineligible subsets, divided by $\sqrt\tau$, is at most
$$
\sqrt{\tau(c)}\,2^{-k/2}(2^{k-0.8t_0}+k+1)=o(1)
$$
uniformly. We may thus use the process $B^*$ retaining only eligible subsets.

For comparison form
$$
\widetilde B(z)=\frac1{\sqrt\tau}\sum_{S\ {\rm eligible}}\sum_{a\mid c}F_z(aU_S)
$$
where given the environment the $U_S$ are independent uniform circle points. For any fixed number of factors, mixed moments of $B^*$ at arbitrary positions or increments agree with those of $\widetilde B$ to error $O(X^{-5})$ after averaging. A bounded weight depending only on the core, label count and giant/non-giant class vector can be included, uniformly for weights of modulus at most one.

Here are the details of this use of the companion. Expand a moment of degree $l$; each position test on one circle is an interval or interval minus its length, with multiplier $a\mid c$. For any fixed choice of $c,k$ and class vector there are at most $O_l(X^{3l})$ choices of labels' subsets and core divisors. Use the upper and lower Fejér polynomials as in §4 there with degree $H=\lceil X^{100(l+1)}\rceil$ and mean error $O(H^{-1/2})$, bounding product errors by a constant times the sum of the nonnegative single-factor errors. Equivalently first expand all centered tests into ordinary intervals and constants. Combining all frequencies belonging to each **same** subset, vectors with every combined frequency zero give exactly the comparison integrals. The others have frequencies of size at most $l H c$ and are covered by (9) there with saving $X^{-500(l+1)^2}$ for sufficiently large $B$. The combined range is permitted since $c\le X^{J/4}$ there with $J\to\infty$. Even after the $O(X)$ cost in (7)–(8) of that paper for averaging over prime boxes, the total error is
$$
\ll_l X^{1+3l}\left(H^{-1/2}+H^l X^{-500(l+1)^2}\right)=O(X^{-5}).
$$
The argument is uniform in endpoints and in restrictions by the coarse data above, and the same diagonalization works through all fixed moment orders. In this comparison the environment is sampled with the box weights, not by replacing its law with independent primes; the latter are used only to estimate the errors.

## 3. The core covariance

For a single uniform circle point $U$ define
$$
K_c(s,t)=\frac1{\tau(c)}\sum_{a,a'\mid c}
\mathbb E F_s(aU)F_t(a'U).
$$
Write $a=gu,a'=gv$ with $(u,v)=1$. There are $1_{uv\mid c}\tau(c/(uv))$ choices of $g$, interpreted as zero if $uv\nmid c$. Absorb $g$ into $U$. Given $R=\{uvU\}$, the residue of $\lfloor uvU\rfloor$ modulo $uv$ is uniform, so its residues modulo $u$ and $v$ are independent. The two conditional means are $F_{\{vs\}}(R)/v$ and $F_{\{ut\}}(R)/u$ almost surely. Therefore
$$
K_c(s,t)=\sum_{(u,v)=1}
 \frac{R_c(uv)}{uv} C(\{vs\},\{ut\}),
\quad R_c(l)=1_{l\mid c}\,\frac{\tau(c/l)}{\tau(c)} .
\tag{4}
$$
This is exactly (1) for the finite valuations of $c$.

For $I=(s,t]$, let $K_c(I,I)$ denote the variance kernel for the increment, and let $d=t-s$. The same conditioning gives an increment factor from a centered circular interval of length $\{vd\}$, divided by $v$, and similarly for $u$. The absolute covariance is at most $\min(vd,ud,1)/(uv)\le d/\sqrt{uv}$, since for two indicators the absolute covariance is at most either mean. In particular
$$
0\le K_c(I,I)\le d\,W(c),\qquad
W(c)=\prod_{p\mid c}\left(1+\frac{2}{\sqrt p-1}\right).
\tag{5}
$$
Indeed the product majorizes the sum of $(uv)^{-1/2}$ over coprime pairs whose prime factors divide $c$.

The variables $W(c)$ have bounded moments of every fixed order, uniformly in $N$ in the box model. In that model $\Pr(l\mid c)\le 2/l$ for large $N$, since before normalization each represented integer has weight at most $1/N$, even with repeated labels, and the core divides it. Expand $W(c)^j$ over squarefree support, obtaining the upper bound
$$
2\prod_p\left(1+\frac{(1+2/(\sqrt p-1))^j-1}{p}\right)<\infty.
$$
The analogous product $W(V)$ over $p$ with $V_p>0$ has the same bounds. The error from omitting prime factors exceeding $P$ in these products and sums tends to zero in mean uniformly: the expansion for the omitted part is the tail of a convergent series. For (4), terms with a prime above $P$ are dominated by the corresponding tail of the expansion of (5). The same holds in the limit.

The Chinese remainder theorem gives convergence in law of the finite core valuations to the $V_p$, since the actual integer has this convergence and the total variation error for events is $o(1)$. Consequently $W(c)$ and the entries of $K_c$ at any finite collection of points converge jointly in distribution to $W(V)$ and (1). The sum (1) is almost surely absolutely and uniformly convergent by $W(V)<\infty$. It is continuous, since $C$ vanishes at both endpoints in either argument, and positive semidefinite by taking cores from finite prime truncations of $V$. Bound (5) also holds in the limit. The conditional Gaussian process thus has a continuous version by the fourth-moment continuity criterion and is zero at both endpoints.

## 4. Finite-dimensional laws and tightness

Conditional on the environment, each independent summand indexed by $S$ in $\widetilde B$ is centered and bounded at every point or increment by
$$
b_N=\sqrt{\tau(c)/2^k}\le X^{-0.30}
$$
eventually by (3). The total covariance is $\#\{S\ {\rm eligible}\}2^{-k}K_c=(1+o(1))K_c$ with a uniform deterministic relative factor. For any fixed linear combination of positions, on $W(c)\le D$ with $D$ fixed, the moment generating function of this sum is
$$
\exp\{\tfrac12 z^2\sigma_N^2+O_{D,z}(b_N)\}
$$
locally uniformly in complex $z$, with $\sigma_N^2$ the conditional variance and constants also depending on the linear combination. This follows by Taylor expansion and summation, since the sum of the absolute third moments is bounded by a constant times $b_N\sigma_N^2$. Hence all conditional moments approach the corresponding centered Gaussian moments there.

Take $D$ at a continuity point of the distribution of $W(V)$. The moment comparison with weight $1_{W(c)\le D}$ and the covariance convergence give on that truncation the corresponding limiting Gaussian-mixture moments for $B^*$. They determine the distribution since the conditional variances on the truncation are bounded. One may normalize by the truncation probability for every sufficiently large such $D$, then use the method of moments and Cramér–Wold. Letting $D$ tend to infinity proves finite-dimensional convergence. The truncation avoids any need to assume that an unbounded variance mixture is moment-determinate.

For tightness, conditional independence, (5), and the bound on a single summand give
$$
\mathbb E\!\left[|\widetilde B(t)-\widetilde B(s)|^4\mid\text{environment}\right]
\le 3d^2 W(c)^2+b_N^2 d\, W(c).
$$
Consequently, by the uniform comparison,
$$
\mathbb E |B^*(t)-B^*(s)|^4\ll d^2+X^{-0.60}d+X^{-5}.
\tag{6}
$$
On the equally spaced grid with $\lceil X^{1/2}\rceil$ subintervals this is $O(d^2)$ for distinct grid points. The linear interpolation satisfies the same fourth-moment bound for all points: within one grid interval multiply the endpoint difference by the fractional length, and otherwise split into at most two partial intervals and a grid increment. This gives tightness in $C[0,1]$ by the Kolmogorov criterion. The largest grid jump is $o_{\mathbb P}(1)$ by (6) and a union bound. Between grid points the process is a nondecreasing counting function minus a linear term with slope in absolute value at most $\sqrt\tau$. Since $\sqrt\tau\le X^{0.39}$ by (3) and the core bound, the maximum error from interpolation is at most the largest grid jump in absolute value plus $O(X^{-0.11})$. This tends to zero in probability.

We can now add the uniformly negligible ineligible terms and transfer the distribution to actual integers. For each $n$ the discrepancy divided by $\sqrt\tau$ is the range of $B_n$. Applying uniform continuity of the range functional proves (2). Finally $K_V(1/2,1/2)\ge1/4$ just from $u=v=1$, since all terms in (1) are nonnegative; hence the limiting range is positive almost surely. Since $\tau(n)\to\infty$ in probability, the asserted sharp exponent follows.

