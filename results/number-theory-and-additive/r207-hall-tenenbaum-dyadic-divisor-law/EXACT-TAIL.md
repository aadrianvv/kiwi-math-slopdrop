# The exact lower-tail constant of the Hall–Tenenbaum dyadic divisor law

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r207.md)
>
> Part II of the same proposed proof. Internal AI review only, not external peer review or Lean verification.

This is the exact-tail argument for the [theorem in Part I](PROOF.md), not a separate counting problem. We use the normalization, prime model and order bounds from that file. The target is the first follow-up to (15) in [Tenenbaum's 2013 survey, author version p. 7](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf#page=7).

Write $`b=\log 2`$ and $`\delta=2b-1`$. Let $`\nu`$ be the limiting distribution function in natural density of the number of occupied dyadic divisor bins divided by the number of divisors. Let $`\Xi_-,\Xi_+`$ be independent Poisson point processes on $`(0,1]`$ and $`(1,\infty)`$, of intensities $`2\,dx/x`$ and $`dx/x`$, respectively. For integer $`\ell\ge1`$ put

```math
N_-(\ell)=\#(\Xi_-\cap(e^{-\ell},1]),\qquad N_+(\ell)=\#(\Xi_+\cap(1,e^\ell]),
```

and define

```math
\mathcal A=\{bN_-(\ell)>\ell,\ bN_+(\ell)<\ell\text{ for every integer }\ell\ge1\}.
```

For a finite or summable set of nonnegative numbers $`P`$ let $`\Sigma(P)`$ be its compact set of all subsums, allowing infinite subsums. The sum of the points of $`\Xi_-`$ is almost surely finite, by its finite expectation. Set

```math
K=\Sigma(\Xi_-),\qquad
\mathcal H=\lim_{D\to\infty}
\frac{|K+\Sigma(\Xi_+\cap(1,e^D])|}{b\,2^{N_+(D)}} ,
```

where $`D`$ runs over integers, $`+`$ denotes addition of sets and $`|\cdot|`$ is length. This limit exists by the union bound over translates.

**Theorem.** With $`\gamma`$ Euler's constant,

```math
\boxed{\displaystyle
\nu(z)\sim \mathfrak c z\quad (z\downarrow0),\qquad
\mathfrak c=\frac{e^\gamma}{\delta}\,
\mathbb E\!\left[\frac{1_{\mathcal A}}{\mathcal H}\right]\in(0,\infty).
}
```

The integrand is defined to be zero off $`\mathcal A`$. In particular $`\mathcal H>0`$ almost surely on $`\mathcal A`$. We give an expectation formula, not a numerical evaluation.

## Prior work and what is new

Scale-invariant Poisson subsums and their role in modeling divisor sets are classical; see [Arratia, §22](https://arxiv.org/pdf/1611.05572#page=16). For the fair-choice law on $`K`$ conditional on $`\Xi_-`$, the existence of an $`L^2`$ density and the positivity of $`|K|`$ already follow from [Peres, Simon and Solomyak, Proposition 1.2(a)](https://arxiv.org/pdf/math/0502200#page=3), since their intensity parameter here is $`2>1/\log 2`$. The proof in §3 below recovers that density while also controlling the approximation from discrete prime labels at the microscopic width $`b e^{-j}`$. Weak convergence of the subsum measures or Hausdorff convergence of their supports alone would not suffice.

The normalization comes from tilting at one **maximizing shell**. The past then carries twice the usual point intensity. We prove that in this regime microscopic occupied intervals converge in measure to the random subsum set, not just in Hausdorff distance. The untilted future contributes normalized translates of that set. All limits below concern the prime model of Part I; no rare-event uniformity of the transfer from integers is needed.

## 1. Localization at the maximum

Use the independent geometric exponents $`V_p`$ of Part I, so $`\Pr(V_p\ge h)=p^{-h}`$ for nonnegative integers $`h`$. Put

```math
y_j=\exp(e^j),\quad m_j=\prod_{p\le y_j}p^{V_p},\quad
S_j=\log\tau(m_j)-j,\quad M=\max_{j\ge0} S_j .
```

Indices $`j`$ are nonnegative integers. The maximum exists almost surely since $`S_j/j\to b-1<0`$: the number of present primes through $`y_j`$ has mean $`j+O(1)`$ and exponentially small relative-deviation probabilities by Mertens and the Bernoulli tail bounds, and almost surely only finitely many primes have $`V_p\ge2`$. The maximizer is unique since $`\exp(h)`$ is irrational for nonzero integral $`h`$ by the transcendence of $`e`$, whereas ratios of divisor counts are rational.

Recall that

```math
L=\lim_{j\to\infty}\frac{|\bigcup_{d\mid m_j}[\log d,\log d+b]|}{b\tau(m_j)},
\quad
C=\lim_{j\to\infty}\frac{\#\{(d,f):d,f\mid m_j,\ |\log(d/f)|\le b\}}{\tau(m_j)}
```

satisfy $`L\ge1/C`$ and $`\Pr(L\le z)=\nu(z)\asymp z`$ for $`0<z<1`$, by Part I. We need the more localized estimates, for $`w\ge1`$,

```math
\Pr(M>w)\ll e^{-w},\qquad \mathbb E[C^2;M\le w]\ll e^w .
\qquad\text{(1)}
```

Indeed $`A_j=\mathbb E\tau(m_j)=\prod_{p\le y_j}(1-1/p)^{-1}\sim e^\gamma e^j`$ by Mertens' product theorem. The first estimate follows by the maximal inequality for the nonnegative martingale $`\tau(m_j)/A_j`$.

For the second, start with independent Poisson numbers of labels of means $`1/p`$, each regarded as a binary coordinate, with associated collision sum $`C_0`$ of Part I, §2. Write $`K_j`$ for the number through $`y_j`$. Conditional on these counts, the bound of Part I, (3), gives

```math
\mathbb E[C_0^2\mid (K_j)]\ll \left(1+\sum_{j\ge0}2^{K_j}e^{-j}\right)^2.
```

The only indexing difference is splitting off the first shell $`\log p\le1`$; the pivot proof there still applies, or one may first condition on the counts without this split and omit the condition on $`K_0`$ below. Couple $`K_j=\Pi(\Lambda_j)`$ with a rate-one Poisson process $`\Pi`$ and $`\Lambda_j=\sum_{p\le y_j}1/p=j+O(1)`$. For a sufficiently large fixed integer $`a`$, $`\Pi(h)\le K_{h+a}`$ and $`K_j\le\Pi(j+a)`$ for all nonnegative integer $`h,j`$. Thus on $`\sup_j(bK_j-j)\le w`$ one has $`\sup_h(b\Pi(h)-h)\le w+a`$, and the parenthesis is $`\ll\sum_{h\ge0}e^{b\Pi(h)-h}`$. The truncated-square estimate proved in Part I, §3, in the proof of (4), now gives

```math
\mathbb E[C_0^2;\ \sup_j(bK_j-j)\le w]\ll e^w.
\qquad\text{(2)}
```

For the geometric law, condition on the finite set $`F`$ of primes with $`V_p\ge2`$ and their exponents. Write $`m_F=\prod_{p\in F}p^{V_p}`$. The remaining exponents are independent bits of parameters $`1/(p+1)`$. They are the Poisson labels conditioned to have no label at $`F`$ and at most one label at every other prime. The reciprocal of this conditioning probability is $`\ll\exp(\sum_{p\in F}1/p)`$, by convergence of $`\prod_p e^{1/p}/(1+1/p)`$. On this conditioning $`M\le w`$ forces $`bK_j-j\le w`$ for these residual counts. By the coprime-factor bound of Part I, §3, $`C\le4\tau(m_F)C_0`$. Applying (2) and averaging proves (1), since

```math
\mathbb E\!\left[\tau(m_F)^2\exp\left(\sum_{p\in F}1/p\right)\right]<\infty
```

by local factors $`1+O(p^{-2})`$.

Take $`u=\log(1/z)`$ and $`B\ge1`$ fixed. The portion of $`\{L\le e^{-u}\}`$ outside $`|M-u|\le B`$ has probability $`O(e^{-u-B})`$ for $`u>B+1`$, by (1) above the window and by $`C\ge e^u`$ and (1) below it. Denote the event $`S_j=M`$ by $`\mathcal A_j`$ and put

```math
s_j=S_j-u,\qquad H_j=e^{S_j}L.
```

Tilt the past through $`y_j`$ by $`\tau(m_j)/A_j`$, keeping the future independent and unchanged, and denote the resulting expectation by $`\mathbb E_j^*`$. We have exactly, up to this controlled truncation,

```math
e^u\nu(e^{-u})
=\sum_{j\ge0} A_j e^{-j}\,
\mathbb E_j^*\!\left[e^{-s_j}1_{\{|s_j|\le B\}}1_{\mathcal A_j}
1_{\{H_j\le e^{s_j}\}}\right]+O(e^{-B}).
\qquad\text{(3)}
```

The implicit constant is absolute. The maximizer event inside the expectation still compares with **all** shells, including the future.

## 2. A common coupling for the tilted past

The tilted past has independent exponents of probabilities

```math
\Pr_*(V_p=h)=(h+1)(1-1/p)^2 p^{-h}.
```

Fix $`P\ge2`$. Retain these laws for $`p\le P`$ and replace them for $`P<p\le y_j`$ by independent Poisson numbers of binary labels of means $`2/p`$. In evaluating the resulting expression, treat each label as contributing two choices independently even for coincident prime names. Thus divisor counts count choices, and the union of intervals uses their logs with multiplicities ignored. This convention preserves monotonicity of the normalized union, and the shell maximum is still unique.

The change in the sum in (3), **after** normalization by $`e^u`$ as displayed there, is at most

```math
O_B\!\left(\left(\sum_{p>P}p^{-2}\right)^{1/2}\right)
\qquad\text{(4)}
```

uniformly in $`u`$. To see this, couple the original and modified tilted pasts once on all primes before truncating at $`y_j`$. Their probabilities for zero and one differ by $`O(p^{-2})`$ and both probabilities of multiplicity at least two are $`O(p^{-2})`$. We can make the two pasts agree at zero or one beyond $`P`$ except on an event of probability $`O(\sum_{p>P}p^{-2})`$ that some bad prime occurs. Use the same independent untilted future in each comparison for a given $`j`$.

In either all-past process, the number of visits to any strip of length $`2B`$ by its walk $`S_j`$ has uniformly bounded second moment, independently of $`P`$. Indeed for some small $`\eta,c>0`$ and all sufficiently large $`j`$,

```math
\mathbb E_* e^{-\eta(S_{j+1}-S_j)}\le e^{-c}.
```

The logarithm of the expectation is $`\eta-2(1-2^{-\eta})+o(1)`$ by summing the prime contributions, uniformly under either choice of local law. Its main term has derivative $`-\delta<0`$ at zero. After the first visit, a visit $`h`$ steps later therefore has probability $`\ll_B e^{-ch}`$ by independence of increments, absorbing any initial shells into the constant. Bounding the probability of two subsequent visits by that of the later one and summing proves the moment assertion. Now use Cauchy–Schwarz on the exceptional coupling event times the sum of the two visit counts, since the other factors in (3) are $`\ll_B1`$. This proves (4).

For fixed $`P`$, condition on any one realization of the retained core and write $`q=\log\tau(m_{\rm core})`$. Only indices with $`y_j\ge P`$ matter in the limit, since for this fixed core the earlier indices leave the strip. The same visit bound for the first moment, starting after the core with any initial value, permits dominated convergence over the core (there are only finitely many earlier indices for fixed $`P`$). We now have

```math
S_j=q+b k-j,\qquad k\sim{\rm Pois}(2\lambda_j),\qquad
\lambda_j=\sum_{P<p\le y_j}1/p=j+O_P(1).
\qquad\text{(5)}
```

Conditional on $`k`$, the labels are independent, with probabilities $`1/(p\lambda_j)`$ on $`P<p\le y_j`$ for $`j`$ sufficiently large. A subscript $`P`$ on a bound indicates dependence on this fixed cutoff.

## 3. Scaling the past at a central anchor

Fix $`P`$ and the core as above. We prove that for **every** sequence $`j\to\infty`$ and conditioned counts $`k=2j+O(\sqrt j)`$ in (5),

```math
(1_{\mathcal A_j}, H_j)\ \Longrightarrow\ (1_{\mathcal A},\mathcal H).
\qquad\text{(6)}
```

Here and throughout (6), conditioning is on the count and core only, not on $`\mathcal A_j`$. We first treat the past, including its microscopic coverage.

Divide all logs by $`e^j`$. Write $`x=e^{-j}\log p`$ for a label location. In this coordinate the past union is the compact set

```math
U_j=e^{-j}\{\log d:d\mid m_{\rm core}\}+\Sigma(\{x_i:1\le i\le k\})+[0,h_j],
\qquad h_j=b e^{-j},
```

where subsums count the labels separately. Let $`\mu_j`$ be the conditional law, given the locations, of the random sum obtained by a uniform core divisor and independent fair choices of the labels, omitting the interval. Define $`\mu`$ similarly for $`\Xi_-`$ with fair choices at every point. We will couple the configurations so that

```math
|U_j\mathbin{\triangle}K|\ \longrightarrow\ 0
\quad\text{in probability}.
\qquad\text{(7)}
```

Order labels in increasing depth $`\ell=0,1,\ldots`$ for shells $`(e^{-\ell-1},e^{-\ell}]`$, in sampling order within each shell. Write $`R_j(l)`$ for the number at depths $`<l`$, and use $`R(l)=N_-(l)`$ for the limit. On every finite set of shells the counts converge jointly to independent Poisson variables of means 2: the probabilities in one trial are $`(1+o(1))/\lambda_j`$ per shell by Mertens, and $`k/\lambda_j\to2`$. Given counts, locations are independent within and across shells, with the reciprocal-prime law there, converging for each fixed shell to the law with density $`1/x`$ on the shell. Thus one can couple to the limit with counts agreeing with probability tending to one on every fixed finite prefix and positions converging there in probability. For example, couple counts on a slowly growing prefix using total variation convergence on each fixed prefix and use common independent quantiles for the positions. Subsequent counts can be sampled conditionally. The expected tail sum of locations at depths $`\ge l`$ is $`\ll e^{-l}`$ in both models, by $`\sum_{p\le t}(\log p)/p\ll\log t`$ and bounded $`k/\lambda_j`$. Consequently the ordered sequences converge in $`\ell^1`$ in probability, padding finite sequences by zeros. The core logs are $`O_{\rm core}(e^{-j})`$. This yields Hausdorff convergence of $`U_j`$ to $`K`$ and weak convergence of $`\mu_j`$ to $`\mu`$ in probability. This alone does not yield (7).

### 3.1. An estimate down to the microscopic width

For a probability measure $`\sigma`$ let $`F_h(\sigma)=\sigma*1_{[0,h]}/h`$. We show

```math
\mu=f\,dx,\quad f\in L^2(\mathbb R)\ \text{a.s.},\qquad
\|F_{h_j}(\mu_j)-f\|_2\ \longrightarrow\ 0\quad\text{in probability}.
\qquad\text{(8)}
```

Choose $`1/b<a<2`$, put $`J_j=j-\lceil 3\log j\rceil`$, and restrict the shell counts to

```math
G_{j,C}=\{al-C\le R_j(l)\le3l+C,\quad 1\le l\le J_j\}.
```

Let $`G_C`$ denote the infinite version for $`R(l)`$. For these $`l`$, the binomial mean of $`R_j(l)`$ is $`(2+O(j^{-1/2}))(l+O_P(1))`$, by Mertens. Chernoff bounds imply that violations for $`l>L`$ have probability $`O_P(e^{-cL})`$ uniformly for large $`j`$ and $`C\ge0`$, and likewise in the limit; constants may depend on the bound in $`k=2j+O(\sqrt j)`$. It follows that $`1_{G_{j,C}}\to1_{G_C}`$ in probability under the coupling for fixed $`C`$, and that the discarded probabilities tend to zero as $`C\to\infty`$ in the limit superior.

For every fixed $`C`$ we claim that, whenever $`r_j,t_j\to0`$ with $`r_j,t_j\ge h_j`$, the quantities

```math
\mathbb E\!\left[1_{G_{j,C}}\left\langle F_{r_j}(\mu_j), F_{t_j}(\mu_j)\right\rangle\right]
\qquad\text{(9)}
```

tend to one finite value depending only on $`C`$ and $`a`$, also the limit of the analogous expression for $`\mu,G_C`$ as the two widths tend to zero without restriction.

In the inner product take two independent samples of the choices given the locations. Their sum difference is a shifted sum of independent coefficients $`0,\pm1`$ on the labels, of probabilities $`1/2,1/4,1/4`$, the shift being the core difference. Average the kernel

```math
W_{r,t}(v)=\frac{|[0,r]\cap[v,v+t]|}{rt}
```

of this difference (with consistent order of subtraction). It is nonnegative, has integral 1, support in $`[-t,r]`$, maximum $`1/\max(r,t)`$ and total variation $`2/\max(r,t)`$.

Use as pivot the first nonzero coefficient among the labels at depths $`<J_j`$. The probability of first difference at label $`i`$ is $`2^{-i}`$, given the counts and existence of that label there. If no difference occurs in these shells, the total contribution on $`G_{j,C}`$ is at most

```math
h_j^{-1}2^{-aJ_j+C}=o(1)
```

since $`ab>1`$. Otherwise, on $`G_{j,C}`$ the pivot depth $`\ell_i`$ obeys $`a\ell_i-C\le i-1`$. Given the counts and other locations, replace the pivot location by the continuous $`dx/x`$ distribution on the same shell. Uniformly over all these shells, the distribution functions differ by $`O(e^{-c j^{3/2}})`$: throughout the shell $`\log p\ge e^{j-J_j}\ge j^3`$, and partial summation of the prime number theorem with classical remainder gives

```math
\sum_{\exp(v)<p\le\exp(w)}1/p
=\log(w/v)+O(e^{-c\sqrt v})\qquad(v\le w\le ev)
```

for large $`v`$. Normalizing by the full shell mass $`1+O(e^{-c j^{3/2}})`$ preserves this error order. Integration by parts against the kernel therefore costs $`O(e^{j-c j^{3/2}})`$ in total, since pivot probabilities sum to at most one. The continuous pivot contribution at $`i`$ is bounded by

```math
2^{-i}e^{1+(i+C)/a}
```

using the shell density and the kernel integral. These bounds are summable in $`i`$.

For each fixed $`i`$, after imposing the first-difference pattern, couple the remaining signs with the limit and use the $`\ell^1`$ convergence above. The root of the affine difference as a function of the pivot location converges in probability, and the pivot shell agrees with its limiting shell with probability tending to one. In the limit the root almost surely misses the shell endpoints: given counts and signs, almost surely at least one later sign is nonzero, with an independent continuously distributed location. Hence the integral against the continuous pivot tends in probability to the shell density at the limiting root, taken as zero outside the shell, regardless of the shrinking widths. The same argument applies in the continuous infinite model, where almost surely a pivot occurs. The bounds on $`G_{j,C}`$ and $`G_C`$, convergence of their indicators and summation over $`i`$ prove the claim for (9).

Applying the claim to the three terms of a squared difference shows that $`F_h(\mu)`$ is Cauchy in mean square over $`G_C`$ and space as $`h\downarrow0`$. Its limit gives a density there by weak convergence of the smoothing, for instance by taking an almost surely $`L^2(dx)`$-convergent subsequence and testing against continuous compactly supported functions. As $`G_C`$ increase to full probability this defines $`f`$ consistently. Also

```math
\lim_{\rho\downarrow0}\limsup_{j\to\infty}
\mathbb E\!\left[1_{G_{j,C}}\|F_{h_j}(\mu_j)-F_\rho(\mu_j)\|_2^2\right]=0.
```

Indeed any failure gives a sequence $`\rho\to0`$ and increasing $`j`$ with $`h_j\le\rho`$ contradicting the common limit in (9). For fixed $`\rho>0`$, $`F_\rho(\mu_j)\to F_\rho(\mu)`$ in $`L^2(dx)`$ in probability by weak convergence and the bounded continuous kernel $`W_{\rho,\rho}`$ in the three inner products. The triangle inequality, then removal of the count restrictions, proves (8).

### 3.2. Positivity on the subsum set

Almost surely $`f>0`$ at almost every point of $`K`$. Indeed, after deleting all points at depths $`<l`$ and multiplying the remaining locations by $`e^l`$, the tail has the same law as $`\Xi_-`$. Its fair-choice law has a density as above, with positive set of positive length and support of finite span. For some constants $`c_0>0`$ and $`C_0<\infty`$ the event that its positive set has measure at least $`c_0`$ and the total of its locations is at most $`C_0`$ has positive probability. Almost surely this occurs for infinitely many $`l`$, by ergodicity of the shift on the independent identically distributed shells after scaling each to $`(e^{-1},1]`$.

For every such $`l`$ and every subsum of the finite prefix, the translate by that subsum of the tail law scaled back by $`e^{-l}`$ is a component of $`\mu`$ of weight $`2^{-R(l)}`$. Thus its density-positive set is contained in $`\{f>0\}`$ up to a null set; there are only countably many such comparisons. Every $`x\in K`$ has a subsum expansion, so the interval centered at $`x`$ of radius $`C_0e^{-l}`$ contains at least $`c_0e^{-l}`$ measure of $`\{f>0\}`$ along this infinite sequence of $`l`$. By the Lebesgue density theorem $`K\setminus\{f>0\}`$ is null.

Since $`F_{h_j}(\mu_j)`$ vanishes off $`U_j`$, (8) now gives $`|K\setminus U_j|\to0`$ in probability by first restricting to $`f\ge\varepsilon`$ and then letting $`\varepsilon\downarrow0`$. The excess $`|U_j\setminus K|`$ tends to zero in probability by Hausdorff convergence and continuity of the lengths of shrinking neighborhoods of a compact set from above. This proves (7).

## 4. The future and the maximizing condition

We continue under the conditioning in (6). The independent future $`p>y_j`$ can be changed to Poisson labels of means $`1/p`$ with total error probability $`O(\sum_{p>y_j}p^{-2})=o(1)`$ over the **whole future**, by the same local comparison as before. Write $`T_j(D)`$ for the locations $`e^{-j}\log p`$ in $`(1,e^D]`$ of these labels, retaining multiplicities, and $`N_{j,+}(D)`$ for their number. Over every fixed number of future shells the location processes converge jointly with the past to the independent process $`\Xi_+`$ by the Poisson means and the conditional location laws. For a future cut at $`D`$ the value of $`H_j`$ is

```math
H_j(D)=\frac{|U_j+\Sigma(T_j(D))|}{b\,2^{N_{j,+}(D)}}.
\qquad\text{(10)}
```

Indeed multiplying the normalized union by $`e^{S_j}`$ cancels the past count and rescales lengths by $`e^{-j}`$. By (7) and continuity of translation in $`L^1`$, for fixed $`D`$ this converges in distribution to the corresponding defining expression for $`\mathcal H`$. One can use the same coupling on finite prefixes as in §3 and restrict to bounded numbers of future labels with arbitrarily small error.

To pass to the whole future, first restrict to $`U_j\subset[0,R]`$, losing arbitrarily little probability by the past span expectation and fixed core. Consider (10) at $`D'>D`$ and group its translates by the choices at depths beyond $`D`$. Before intersections between these groups are accounted for, the normalized length is $`H_j(D)`$. The loss is at most $`R/b`$ times the normalized count of pairs of future subsets whose sums differ by at most $`R`$ and whose choices differ at some label beyond $`D`$; normalization here is by $`2^{N_{j,+}(D')}`$. This follows by bounding the intersections between different groups by sums of individual translate intersections. In the signed difference count, each coordinate has weights $`1,1/2,1/2`$ for $`0,+1,-1`$ as in Part I, (1).

Order future labels by increasing shell $`\ell`$ corresponding to $`(e^{\ell-1},e^\ell]`$, in sampling order within a shell. Given shell counts, use the last active coordinate $`i`$ as pivot. In shell $`\ell`$ the chance it lies in any interval of length $`2R`$ is $`\ll_R e^{-\ell}`$ uniformly for large $`j`$, by the reciprocal-prime interval estimate in §3.1. The total sign weight for last active index $`i`$ is $`2^{i-1}`$. Hence the conditional expected upper bound on the loss, uniform as $`D'\to\infty`$, is

```math
\ll_R \sum_{\ell>D}2^{N_{j,+}(\ell)}e^{-\ell}.
```

Here we may first condition on the past, which is independent. For any $`1<a'<1/b`$, the counts satisfy $`N_{j,+}(\ell)\le a'\ell+C'`$ for all $`\ell\ge1`$ with probability tending uniformly to one as $`C'\to\infty`$, by Chernoff and the means $`\ell+O(1)`$. On this restriction the displayed tail tends to zero uniformly as $`D\to\infty`$. By Markov's inequality, this proves approximation of $`H_j`$ by $`H_j(D)`$ in probability in the required two-limit sense.

The event $`\mathcal A_j`$ requires $`S_j-S_{j-l}>0`$ for $`1\le l\le j`$ and $`S_{j+l}-S_j<0`$ for $`l\ge1`$. For each fixed $`l`$ these comparisons are exactly

```math
bR_j(l)>l,\qquad bN_{j,+}(l)<l
```

for large $`j`$ in our modified model, since the last $`l`$ past shells are then above the core. For the full range $`1\le l\le j`$, the past difference is at least $`bR_j(l)-l`$; the core only helps. The binomial means of $`R_j(l)`$ are $`(2+O(j^{-1/2}))(l+O_P(1))`$ throughout this range, using the cutoff $`P`$ when $`y_{j-l}<P`$. Therefore the probability of failure of any past comparison beyond $`D`$ is $`\ll_P e^{-cD}`$ by Chernoff and $`2b>1`$. The analogous future probability is $`\ll e^{-cD}`$ since $`b<1`$. These bounds apply also to the limiting processes, without any core. Finite-prefix comparisons converge together with (10) by the coupled counts in §§3–4. This proves (6).

## 5. Averaging the anchor phase

For clarity we prove the needed renewal calculation. Continue with fixed $`B,P`$ and core, and write $`j_0=u/\delta`$. Consider the modified sum in (3), so that (5) applies. On the strip $`s=q+bk-j-u\in[-B,B]`$ there are $`O_B(1)`$ possible $`k`$ for each $`j`$. Indices $`|j-j_0|>T\sqrt u`$ give a contribution tending to zero as first $`u\to\infty`$ in limit superior and then $`T\to\infty`$. Indeed on $`j_0/2\le j\le2j_0`$ the individual count probabilities are

```math
\ll_{P,q,B}j^{-1/2}\exp\left(-c\frac{(u-\delta j)^2}{j}\right)
```

by Stirling and $`k-2\lambda_j=(u-\delta j)/b+O_{P,q,B}(1)`$. Outside this range the strip probabilities are exponentially small in $`j+u`$ by the Poisson deviations, with any finitely many early indices harmless. On the central range $`|j-j_0|\le T\sqrt u`$, the same Stirling formula gives

```math
\Pr(k)=g_u(j)+o_T(u^{-1/2}),\qquad
g_u(j)=\frac1{\sqrt{4\pi j}}\exp\left(-\frac{(u-\delta j)^2}{4b^2j}\right)
\qquad\text{(11)}
```

uniformly on the strip for fixed core and cutoffs. All these central choices have $`k=2j+O_T(\sqrt j)`$.

For a continuous function $`\varphi`$ on $`[-B,B]`$ put

```math
F(v)=\sum_{k\in\mathbb Z:\ |b(k+v)|\le B}\varphi(b(k+v)).
```

This is bounded, one-periodic and piecewise continuous, of integral $`b^{-1}\int_{-B}^B\varphi(s)\,ds`$ over a period. Since $`1/b`$ is irrational (again by the transcendence of $`e`$), averages of $`F((q-u-j)/b)`$ over consecutive $`j`$-blocks of length tending to infinity approach this integral uniformly in the starting phase. For continuous functions this follows from the geometric sum for each nonconstant Fourier mode and uniform trigonometric approximation; continuous upper and lower approximations with arbitrarily close integrals give the stated case.

Use blocks of $`\lfloor u^{1/4}\rfloor`$ terms in the central range. There $`\sup g_u=O_T(u^{-1/2})`$ and $`\sup|g_u'|=O_T(u^{-1})`$, so replacement by one value per block costs $`o_T(1)`$ in the total sum and end blocks are negligible. Thus the lattice average with weights (11) multiplies the period integral by the limiting sum of $`g_u(j)`$. On writing $`j=u/\delta+t\sqrt u`$, the latter, as $`u\to\infty`$ followed by $`T\to\infty`$, is

```math
\int_{\mathbb R}\frac{\sqrt\delta}{\sqrt{4\pi}}\,
 \exp\!\left(-\frac{\delta^3t^2}{4b^2}\right)dt
=\frac b\delta .
```

All relevant lattice counts are nonnegative on central blocks. The resulting measure in $`s`$ is precisely $`\delta^{-1}ds`$ on $`[-B,B]`$.

For a bounded continuous test function of $`(s,1_{\mathcal A_j},H_j)`$, its expectation conditional on $`k`$ on the central strip can be replaced uniformly, up to $`o_T(1)`$, by the expectation with $`(1_{\mathcal A},\mathcal H)`$ and the same $`s`$. Otherwise a sequence of violating $`j,k`$ would have a subsequence with $`s`$ convergent by compactness, contradicting (6) and joint weak convergence with that deterministic $`s`$. The total strip weights are bounded. Hence the preceding calculation gives weak convergence of the summed joint measures to $`\delta^{-1}ds`$ times the law of $`(1_{\mathcal A},\mathcal H)`$, or $`e^\gamma`$ times that measure with the weights $`A_j e^{-j}`$ included. In particular the test in (3) is valid: the boundary $`\mathcal H=e^s`$ is null for this product measure by integrating in $`s`$, even if $`\mathcal H`$ has atoms.

The limit is independent of the core. Average over it by §2, then let $`P\to\infty`$ using (4) for fixed $`B`$. We have proved

```math
\limsup_{u\to\infty}
\left|e^u\nu(e^{-u})-\frac{e^\gamma}{\delta}
 \int_{-B}^B e^{-s}\Pr(\mathcal A,\mathcal H\le e^s)\,ds\right|
\ll e^{-B}.
```

The integrals increase to a finite and strictly positive limit by this bound and Part I's $`\nu(z)\asymp z`$. Monotone convergence and integration first in $`s`$ give the asserted expectation formula, completing the proof.
