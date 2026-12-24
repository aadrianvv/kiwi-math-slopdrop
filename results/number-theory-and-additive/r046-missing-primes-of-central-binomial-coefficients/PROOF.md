# Poisson fluctuations for the least nondivisor of the central binomial coefficient

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r046.md)

**Statement.** Let $`n`$ be uniform on the integers in $`[X,2X)`$. Write

```math
a=\log 2,\quad u=\sqrt{a\log X},\quad P=e^u\sqrt u,\quad J=\log X/\log P.
```

Along any sequence on which $`\{J\}\to\theta\in[0,1]`$, the points $`\log(p/P)`$ for primes $`p\nmid \binom{2n}{n}`$ converge to a Poisson process of intensity

```math
d\mu(x)=e^{2x}2^{\{\theta-x/a\}}\,dx.
```

In particular, for $`A(n)=\min\{d\ge1:d\nmid\binom{2n}{n}\}`$ and every fixed real $`z`$,

```math
\Pr(A(n)>Pe^z)\longrightarrow \exp(-\mu((-\infty,z])).
```

Here $`\{y\}`$ is the fractional part and logs are natural. We prove convergence of point processes on bounded windows and control the left tail separately. The last two sections give the explicit phase dependence and an extension to typical short intervals. These are bounded-window limits, not uniform asymptotics with $`z`$ growing.

## Prior work and what is new

[Erdős, Graham, Ruzsa and Straus (1975), p. 91, (8)](https://static.renyi.hu/~p_erdos/1975-27.pdf#page=9) recorded the coarser density-one order of $`\log A(n)`$. The scale and the negative answer to [Erdős #731](https://www.erdosproblems.com/731) for dyadically regular approximations are due to [Li, Theorems 1.3 and 1.10](https://arxiv.org/pdf/2606.29062v2#page=5). Li also credits a heuristic of Zeraoulia Rafik, but [explicitly leaves the bounded-window law open](https://arxiv.org/pdf/2606.29062v2#page=6).

Here the integer number of relevant digit positions produces a phase-dependent Poisson law. This gives the subsequential distribution of $`A(n)`$, corrects the unmodulated prediction and extends to typical short intervals in the range below. [Koch, Theorem 1](https://zenodo.org/records/24697627) considers exact recovery from rounded inputs, a different question. See the [comparison notes](PRIOR.md).

## Reduction

By Kummer, the valuation is the number of $`j\ge1`$ for which $`\{n/p^j\}\ge1/2`$. Put $`R_p=\lfloor\log X/\log p\rfloor`$. For $`p\asymp P`$, on fixed compact log-offset intervals avoiding the transitions $`\theta-x/a\in\mathbb Z`$, we have

```math
R_p=J+O(1),\qquad \delta\le\{\log X/\log p\}\le1-\delta
```

for fixed $`0<\delta<1/2`$, by expansion $`\log X/\log p=J-x/a+o(1)`$ at $`x=\log(p/P)`$. Hence only $`j\le R_p`$ matter. Also

```math
2^{-R_p}=(1+o(1)) e^{-u}\sqrt u\,e^x2^{\{\theta-x/a\}}
```

uniformly there. By the prime number theorem the sum of these weights tends to the interval's $`\mu`$-mass.

We will prove the following estimate. Take finitely many fixed closed log-offset intervals as above with positive mutual gaps and lengths below $`a/10`$. Let $`N_i`$ count missing primes in interval $`i`$. For exponents $`b_i`$ in $`\{0,1,2\}`$, with at most one equal to 2, we have

```math
\mathbb E\prod_i(N_i)_{b_i}\to\prod_i\mu(I_i)^{b_i},
```

where parentheses denote falling factorials.

## Fourier comparison

For each of $`k=\sum b_i\ge1`$ distinct primes in such a tuple, choose slots $`w=p^{-j}`$, $`1\le j\le R_p`$. We test that $`\{nw\}<1/2`$ in all chosen slots. Use real trigonometric majorant $`U`$ and minorant $`D`$ of degree $`H`$, each bounded by 2 in absolute value, with means $`1/2+O(H^{-1/2})`$. Indeed convolve the indicator of the half-circle expanded or shrunk by $`H^{-1/2}`$ at both ends with the degree $`H`$ Fejér kernel, then add or subtract its tail mass beyond that distance, which is $`O(H^{-1/2})`$ by the kernel formula. Bound the intersection indicator above by the product of $`U`$ and below by this product minus the sum of products replacing a single $`U`$ by $`U-D`$, by telescoping.

Here are two sufficient conditions to replace each such product average by its constant contribution (product of the individual means), with error $`o(2^{-L}/u)`$ for $`L`$ chosen slots in case (i), or $`o((\int U)^L)`$ for the upper product in case (ii).

1. All slots retained, $`H=\lceil u^4\rceil`$. Every nontrivial integer combination of slots with coefficients at most $`H`$ in absolute value has magnitude at least $`P^{-\eta}w`$ where $`w`$ is the largest participating slot and $`\eta=\delta/4`$.
2. At least the two last slots per prime omitted, with $`H`$ fixed and large. The analogous bound is $`cP^{-1}w`$ for some fixed $`c>0`$.

Indeed the combination has magnitude below $`1/2`$ by the triangle inequality. If $`w=p^{-j}`$, write $`d=R_p-j`$. Then $`Xw\ge p^{d+\delta}`$, and at most $`k(d+O(1))`$ slots can participate since all logs of primes differ by $`O(1)`$ and $`J=O(u)`$. The geometric series estimate bounds the average of each nonconstant character by $`O(P^\eta/p^{d+\delta})`$ or $`O(P/p^{d+\delta})`$, respectively. After division by $`(\int U)^L`$ the total absolute coefficient weight for this leading slot is at most $`(CH)^{k(d+O(1))}`$, using the uniform coefficient bounds and the lower bound on $`\int U`$, also for a single replaced factor. Since $`d\ge2`$ in the second case the resulting sum over $`O(u)`$ possible leading slots decays exponentially in $`u`$. In (i) $`(\int U)^L=(1+o(1))2^{-L}`$, and the sum of the constant correction terms is $`O(LH^{-1/2})2^{-L}`$. Thus the probability in (i) is $`(1+o(1))2^{-L}`$.

## Exceptional tuples

All but $`O(P^{k-\eta}u^{O_k(1)})`$ tuples satisfy (i). Otherwise truncate a violating combination to participating slots at least $`wP^{-1/2}`$, retaining at most one per prime. The truncated sum has absolute value at most $`2wP^{-\eta}`$. Enumerate these slot indices and coefficients in polynomially many ways in $`u`$, and fix all primes except the leading $`p`$. This leaves

```math
|m+Cp^j|\le 2P^{-\eta},\qquad m\ne0
```

with $`m`$ integral and $`C`$ fixed, restricting $`p`$ to an interval of length $`O(P^{1-\eta})`$ by taking logarithms (or no solutions).

Uniformly even on exceptional tuples we claim that deletion of $`o(u)`$ slots suffices for (ii). First drop indices $`j<\sqrt u`$ and the top two levels per prime. Across different intervals discard all slots in pairs whose ratios lie in $`[u^{-2},u^2]`$. This costs $`O(\log u)`$ slots, since comparability of $`p^{-j},r^{-l}`$ implies $`j-l=O(1)`$ and at fixed difference the log-ratio has slope bounded away from zero by the gap.

If a doubled interval occurs let $`p<q`$ be its primes. For common retained indices put $`\lambda=\log(q/p)`$ and $`s_j=1-e^{-j\lambda}`$. For each $`1\le |h|,|h'|\le H`$ with $`h+h'\ne0`$ discard the pair at indices where

```math
|h+h'e^{-j\lambda}|<u^{-1/4}.
```

This costs $`O_H(u^{3/4})`$ since any occurrence forces $`j\lambda`$ into an interval of length $`O_H(u^{-1/4})`$ bounded away from 0, so that $`\lambda\gg_H 1/u`$. Also discard pairs for which $`p^{-j}s_j`$ is within factor $`u^2`$ of any slot from another interval. Again $`l-j=O(1)`$ as $`s_j\gg\sqrt u/P`$, and the derivative of $`\log s_j`$ is at most $`1/j`$, so the gap argument costs $`O(\log u)`$.

Group each combination by index within the doubled interval, leaving all other terms as singletons. A nonempty doubled-interval group at $`j`$ has magnitude between $`c_H p^{-j}\sqrt u/P`$ and $`2Hp^{-j}`$. Indeed this holds for balanced coefficients by the bound on $`s_j`$, for unbalanced nonzero coefficients by the discards, and for singletons since $`q^{-j}/p^{-j}\ge P^{-1/5}`$ by the width assumption. Thus groups within this interval at different indices are separated by a factor tending to infinity. Against other intervals a balanced group is separated by the residual comparison using $`s_j`$, an unbalanced two-term group by the original comparison and its $`u^{-1/4}`$ lower bound relative to $`p^{-j}`$, and singletons by the original comparison. All group magnitudes therefore have successive ratios tending uniformly to infinity when sorted. The largest dominates the sum by the geometric series, proving (ii).

Choosing $`H`$ sufficiently large depending on $`k,\eta`$, the uniform upper bound is consequently

```math
(1+o(1))(1/2+O(H^{-1/2}))^{kJ-o(u)}\le P^{-k+\eta/2}.
```

Thus exceptional tuples contribute $`o(1)`$, also with product weights. On remaining tuples (i) applies. Summing and omitting repeated primes (each individual weight is $`o(1)`$) proves the asserted factorial moment estimates.

## Removing truncations

For any $`p`$ the low $`R_p`$ digits have distribution dominated by a constant times uniform, by reduction modulo $`p^{R_p}\le X`$. Under uniform digits, every digit at least $`\lceil p/2\rceil`$ forces a carry, independently with probability at least $`1/3`$. For $`p^b\le Pe^z,\ b\ge2`$, we have $`p\ll_z\sqrt P`$, $`b/R_p=O_z(1/u)`$, so

```math
\Pr(v_p<b)\ll \exp[-(\log(3/2)-o(1))R_p]
```

by summing the first $`b`$ binomial probabilities (or bounding the binomial coefficients by $`(eR_p/i)^i`$). As $`R_p\ge(2-o(1))u/a`$, summing over $`O_z(u\sqrt P)`$ possibilities is negligible, also covering missing primes $`p\le \sqrt P`$ by the same estimate with $`b=1`$.

For $`p>\sqrt P`$ up to $`Pe^z`$, the digit bound gives missing probability $`O(2^{-R_p})`$, since each forced digit probability is $`1/2+O(1/p)`$. This weight is $`O(p e^{-2u})`$ by $`u^2/\log p+\log p\ge2u`$. By the prime number theorem the expected count below $`Pe^{-M}`$ is $`O(e^{-2M})+o(1)`$ for fixed large $`M`$, and expected counts in any fixed finite union of subintervals of a compact log-offset window are bounded in limsup by a window-dependent constant times total length.

In a compact window choose intervals as above of mesh at most $`\epsilon`$, covering all except length $`O(\epsilon)`$, avoiding the transition points and prescribed finitely many endpoints. For any step function $`f`$ with these endpoints and values in $`[0,1]`$, evaluate the expectation of the product of $`1-f(x)`$ over the process. Replacing counts by occupancy indicators costs $`O(\epsilon)`$ in limsup by the expected-count bound for the removed gaps and $`\sum_i\mathbb E(N_i)_2\to\sum_i\mu(I_i)^2=O(\epsilon)`$. Expand the occupancy product by Bonferroni, valid also for weights in $`[0,1]`$ by independent thinning. In each fixed order $`t`$ the replacement of indicators back by counts costs $`O_t(\epsilon)`$ in limsup. Bound each product difference by the sum replacing one count by $`(N_i)_2`$ and keeping the others, and apply the proved estimates, using bounded total mass. The order-$`t`$ count sum converges by those estimates to the elementary symmetric polynomial in $`f(I_i)\mu(I_i)`$, which tends as $`\epsilon\to0`$ to $`(\int f\,d\mu)^t/t!`$. Taking successively the sequence limit bounds, mesh to zero and Bonferroni orders to infinity gives $`\exp(-\int f\,d\mu)`$, proving joint Poisson counts. Finally take $`f`$ the indicator of $`[-M,z]`$, then let $`M`$ grow. Since the least nondivisor is a prime power, the tail and higher-power estimates prove the threshold assertion.

## Consequences and background

Writing $`b=\{\theta-z/a\}`$, direct integration gives

```math
\mu((-\infty,z])=e^{2z}(2^b-4^b/3).
```

Indeed divide by $`e^{2z}`$ and integrate in $`t=z-x`$, first over $`0<t<a(1-b)`$ and then successive intervals of length $`a`$, a geometric series of ratio $`1/4`$. Every phase occurs because $`J`$ increases unboundedly with vanishing increments as $`X`$ ranges over integers. Thus with $`F=\sqrt2 P`$ and fixed $`r>0`$, the subsequential limits of $`\Pr(A(n)>rF)`$ fill

```math
[\exp(-3r^2/2),\exp(-4r^2/3)].
```

The same conclusion holds with $`F`$ evaluated at $`n`$ instead of $`X`$ since $`F(n)/F(X)\to1`$ uniformly on the dyadic interval. A single natural-density limit would also force the same limit on dyadic intervals by subtraction of prefix counts. This corrects the unmodulated prediction $`\exp(-r^2)`$ attributed to [Zeraoulia Rafik, 26 April 2026](https://www.erdosproblems.com/forum/thread/731) in [Eric Li, 27 June 2026, revised 26 July, pp. 2–3](https://arxiv.org/pdf/2606.29062v2#page=2). Li establishes the fluctuation scale up to bounded log errors in probability, mesoscopic two-sided lower-tail orders, an upper-tail bound, and the negative answer to [Erdős #731](https://www.erdosproblems.com/731) under dyadic regularity. Li explicitly leaves the bounded-window law unresolved. The proof here uses neither of those predictions nor Li's estimates.

## Typical short intervals

A further consequence is the same distribution in almost all intervals of integer length $`H`$ starting at $`n\in[X,2X)`$, whenever $`H=o(X)`$ and $`\log H/\log P\to\infty`$. More precisely, for each fixed test function as in the final Bonferroni argument (or each fixed threshold $`z`$), the conditional expectation over $`n+h,\ 0\le h<H`$, converges in probability over $`n`$ to the same limit along the phase subsequence. To prove this take two independent uniform shifts $`h_1,h_2`$ in this range. We show the joint processes for $`n+h_1,n+h_2`$ converge to independent copies. Their product formula gives convergence in second mean of the claimed conditional expectations.

In detail, count points with labels 1 and 2, using the same mesh of spatial intervals for both. In each bin we need at most one label specified except possibly in one doubled bin, where two labels (possibly equal) may be specified. Within equal labels always take distinct primes. For all distinct primes the estimates above are uniform conditional on the shifts. For regular primes there are no higher carries since $`n+h_i\le3X`$, and all Fourier coefficients simply acquire phases. The truncation bounds by reduction modulo prime powers are likewise uniform. In the doubled bin with different labels an equal prime $`p`$ is possible. Its contribution tends to zero.

In a tuple with a repeated $`p`$, collapse the two occurrences to one and test the resulting distinct primes with their assigned shifts as before. In addition require the second occurrence to pass the first $`m`$ digit tests, with **$`m`$ fixed**. To allow for other primes carrying the second label as well, average over both $`n`$ and the independent shifts. For typical collapsed tuples satisfying (i) with coefficient bound $`2H_0`$, $`H_0=\lceil u^4\rceil`$, expand upper polynomials of degree $`H_0`$ at all slots including these $`m`$ additional ones. When any collapsed frequency coefficient is nonzero, the geometric-series estimate in $`n`$ applies to the combined coefficients. The weight count increases by at most a polynomial in $`u`$ for fixed $`m`$ because there are only $`(2H_0+1)^m`$ extra index choices (the corresponding original $`m`$ coefficients are then determined by the combined coefficients). This is harmless against exponential error. If every collapsed frequency coefficient is zero, all frequencies except the duplicated first $`m`$ slots have coefficient zero. Any nonconstant term then has a shift frequency of magnitude at least $`p^{-m}`$, by the common denominator and uniqueness for bounded signed digits ($`2H_0<p`$ eventually), and less than $`1/2`$. Its shift average is $`O(p^m/H)`$, negligible even after the polynomial factor. Thus the limsup contribution from these tuples is at most $`2^{-m}`$ times the product of the collapsed interval masses. For exceptional collapsed tuples drop the second occurrence and use the same uniform upper bound (ii) and exceptional tuple count. Letting $`m`$ grow proves the claim.

The occupancy argument now uses at most one point of either label per spatial bin. Its error is controlled by the factorial moment of the total count in that bin, including cross-label products. In each fixed order use the weight for the label of the unique point when present (choose any one on collisions), and then replace by the sum of weights over all points there. The same one-doubled-bin error bound applies. The elementary symmetric polynomial now has entries $`(f_1(I_i)+f_2(I_i))\mu(I_i)`$, giving the independent product limit.
