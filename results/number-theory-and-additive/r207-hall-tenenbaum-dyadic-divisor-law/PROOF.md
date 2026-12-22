# The lower tail and continuity of the Hall–Tenenbaum dyadic divisor law

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r207.md)
>
> Proposed proof. Internal AI review only, not external peer review or Lean verification.

## Statement

For a positive integer $`n`$, let $`\tau(n)`$ be its number of positive divisors. Let $`\tau^+(n)`$ count the occupied dyadic intervals: the integers $`k\ge0`$ such that some divisor of $`n`$ belongs to $`[2^k,2^{k+1})`$. Write

```math
\nu(z)=\lim_{N\to\infty}\frac1N\#\{n\le N:\tau^+(n)/\tau(n)\le z\}.
```

**Theorem.** This limit exists for every real $`z`$. The function $`\nu`$ is continuous everywhere, and for some finite, strictly positive constant $`\mathfrak c`$,

```math
\boxed{\displaystyle \nu(z)\sim\mathfrak c\,z\qquad(z\downarrow0).}
```

This file, **Part I**, proves continuity and the matching bounds $`z\ll \nu(z)\ll z`$ for $`0<z<1`$. [Part II](EXACT-TAIL.md) proves the asymptotic equivalent and gives a Poisson expectation for $`\mathfrak c`$. The natural density is taken **first** at each fixed threshold. No uniform equivalent in a joint limit of $`N`$ and $`z`$ is asserted. By continuity the same law applies with a strict threshold. Either half-open convention for the bins gives this law, as checked in §7.

## Prior work and what is new

[Erdős and Tenenbaum (1981), pp. 18–19, C4, Theorem 1 and the following remark](https://tenenb.perso.math.cnrs.fr/PPP/structure-div.pdf#page=4) disproved the original zero-limit conjecture now listed as [Erdős #448](https://www.erdosproblems.com/448). Their remark already anticipates a continuous distribution. [Hall and Tenenbaum, *Divisors* (1988), Chapter 4](https://doi.org/10.1017/CBO9780511566004.007) established existence of the limiting distribution and the earlier two-sided bounds.

[Tenenbaum's 2013 survey, author version pp. 6–7, (15)](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf#page=7) records these bounds,

```math
\frac{z}{\sqrt{\log(2/z)}}\ll\nu(z)\ll z\log(2/z)\qquad(0<z<1),
```

notes continuity at zero and proves continuity at one. He asks to improve (15) and to determine the points of discontinuity, if any. The contribution here is the **linear lower-tail equivalent and continuity at every threshold**. No new solution to #448 is claimed. [Uyar's formalization note](https://aliuyar.dev/math/hall-tenenbaum-erdos-448-lean4/) treats prior existence and upper-bound results, not these two follow-ups.

The use of unions of logarithmic divisor intervals and equidistribution of divisor phases is classical; see the same survey, especially the discussion before (15) and the proof of Theorem 1. We identify the law by a normalized union in an independent prime model. A conditional **second** moment for a collision sum, paired with exponential tilting of a Poisson walk, removes the logarithmic loss in the upper bound. Visits of the tilted walk to a height strip give the lower bound. For continuity we show that adding one previously absent prime strictly decreases the limiting normalized length almost surely. Part II localizes at a maximizing shell and controls the interval union at its shrinking width.

## 1. A normalized union and a collision sum

Put $`b=\log 2`$. For $`m\ge1`$ write

```math
\mathcal U(m)=\bigcup_{d\mid m}[\log d,\log d+b],\quad
L(m)=\frac{|\mathcal U(m)|}{b\tau(m)},\quad
C(m)=\frac1{\tau(m)}
\sum_{d,e\mid m}1_{\{|\log(d/e)|\le b\}},
```

where $`|\cdot|`$ denotes length. Cauchy–Schwarz on the sum of the interval indicators gives $`L(m)\ge1/C(m)`$. Adding a coprime factor cannot increase $`L`$, by the union bound over its translates.

For any vector $`V=(V_p)`$ of finite nonnegative integer exponents define $`m_y=\prod_{p\le y}p^{V_p}`$. We always have a limit $`L(V)=\lim_{y\to\infty}L(m_y)`$. Also $`C(m_y)`$ increases to

```math
C(V)=\sum_s \prod_p \left(1-\frac{|s_p|}{V_p+1}\right)
1_{\{|\sum_p s_p\log p|\le b\}},
\qquad\text{(1)}
```

summing over finitely supported integers $`|s_p|\le V_p`$. This follows by counting pairs with given differences in the exponents. All factors outside the support equal one. For finite vectors the same notation includes ordinary integers. The random $`V_p`$ will be independent with $`\Pr(V_p\ge h)=p^{-h}`$ for $`h=0,1,\ldots`$.

## 2. A conditional collision bound

First consider independent Poisson numbers of labels at each prime with means $`1/p`$. Each label is treated as a separate binary coordinate: an assignment in (1) now uses $`s\in\{-1,0,1\}`$ per label with weights $`q(0)=1`$, $`q(1)=q(-1)=1/2`$. Denote this sum by $`C_0`$, still requiring finite support and allowing equal labels.

Group the primes by $`\log p\le e`$ in shell 0, and $`e^j<\log p\le e^{j+1}`$ in shell $`j\ge1`$. Write $`K_j`$ for the total number of labels through shell $`j`$, and order by increasing shell, in sampling order within each shell. Conditional on the counts the labels are independent, with probabilities proportional to $`1/p`$ in each shell. If label $`i`$ lies in shell $`j(i)`$, the probability that its logarithm belongs to any interval of fixed bounded length is

```math
\ll_b e^{-j(i)}
\qquad\text{(2)}
```

for lengths bounded in terms of $`b`$. This follows by partial summation of the prime number theorem, since the shell means tend to one. Finitely many small shells are absorbed into the constant.

We claim

```math
\mathbb E(C_0^2\mid\text{counts})\ll
\left(1+\sum_{j\ge0}2^{K_j}e^{-j}\right)^2 .
\qquad\text{(3)}
```

Work through a finite number of shells, then pass to the limit by monotone convergence. Two assignments give columns $`(u,v)\in\{-1,0,1\}^2`$ with weight $`q(u)q(v)`$. Total column weight is 4, and on any line through the origin it is at most 2: the coordinate axes give 2 and the diagonals $`3/2`$. Let $`i`$ be the last nonzero column. If all columns are parallel, the total weight for this choice is $`\ll 2^i`$, and the log of the $`i`$th label lies in a bounded interval, given the others. Otherwise let $`h<i`$ be the last index with column independent of that at $`i`$. The total weight is $`\ll 2^{i-h}4^h=2^{i+h}`$ by using the line bound between the two pivots. Given all nonpivots, the two log constraints put the pivot logs in intervals of bounded length by the nonzero integer determinant. Applying (2) to both and summing proves (3), since $`\sum_{i:j(i)=j}2^i\le 2^{K_j+1}`$. The all-zero case contributes one.

## 3. The walk estimate and the upper tail bound

By Mertens' theorem the Poisson time of $`K_j`$ is $`\sum_{\log p\le e^{j+1}}1/p=j+O(1)`$. Couple all counts to a rate-one Poisson process $`\Pi`$ and choose a fixed positive integer $`d`$ large enough that $`K_j\le \Pi(j+d)`$. Thus the parenthesis in (3) is bounded by a constant times

```math
S=\sum_{j\ge0}e^{S_j},\qquad S_j=(\log 2)\Pi(j)-j .
```

We give an elementary proof of

```math
\Pr(S>u)\ll 1/u\quad(u\ge1).
\qquad\text{(4)}
```

The process $`e^{S_j}`$ is a mean-one martingale, so the probability that some $`S_j>\log u`$ is at most $`1/u`$. Tilting through time $`j`$ by $`e^{S_j}`$ changes the process up to that time to rate two, with positive drift $`2\log 2-1`$ for the walk; write $`\Pr_*,\mathbb E_*`$ for this law. Let $`w=\log u`$. By summing the square and using this tilt for $`i\le j`$,

```math
\mathbb E[S^2\,1_{\{\sup S_j\le w\}}]
\le 2\sum_{i\le j}\mathbb E_*[e^{S_i}1_{\{S_i\le w,\ S_j\le w\}}]
\ll\sum_i\mathbb E_*[e^{S_i}(1+w-S_i)1_{\{S_i\le w\}}].
```

Indeed the expected number of times a fresh positive-drift walk stays below $`z\ge0`$ is $`O(1+z)`$: beyond a sufficiently large constant times $`1+z`$ use the exponential Poisson lower-tail bound. Moreover the expected total number of visits to any interval of length one is uniformly bounded. After first entry, further visits are bounded in expectation by $`\sum_{h\ge1}\Pr_*(S_h\le1)<\infty`$ by independent increments. Grouping $`S_i`$ in unit intervals below $`w`$ now gives a bound $`\ll e^w`$ for the last display. Markov's inequality proves (4).

Conditionally applying Markov with (3) and then integrating (4) gives $`\Pr(C_0>u)\ll 1/u`$: indeed $`\mathbb E\min(1,c S^2/u^2)\ll1/u`$ by integration of the tail. In particular $`C_0`$ is finite almost surely.

Return to the geometric exponents by writing $`V_p=2B_p+E_p`$ with independent $`B_p,E_p`$, where $`\Pr(B_p\ge h)=p^{-2h}`$ and $`\Pr(E_p=1)=1/(p+1)`$, $`E_p`$ binary. Couple $`E_p`$ to the indicator of a Poisson label being present by thinning, since $`1/(p+1)\le1-e^{-1/p}`$, independently of $`B`$. Then $`C(E)\le C_0`$ by retaining one label for each present bit. Almost surely only finitely many $`B_p`$ are nonzero, and

```math
D_B=\prod_{p:B_p>0}(2B_p+2),\qquad \mathbb E D_B<\infty
```

by the convergent local $`1+O(p^{-2})`$ factors.

For coprime $`a,m`$ we have $`C(am)\le 4\tau(a) C(m)`$. Indeed the number of pairs of divisors of $`m`$ with log difference in any translate of $`[-b,b]`$ is at most $`4\tau(m)C(m)`$: group their logarithms in half-open bins of length $`b`$, use at most four possible index differences for any fixed translate and Cauchy–Schwarz for the correlation at each difference. The sum of squared occupancies is at most $`\tau(m) C(m)`$. More explicitly the index difference must be at distance strictly less than one from the actual log difference divided by $`b`$; over an interval of normalized length two this is an open interval of length four, containing at most four integers. Summing over the two divisors from $`a`$ and normalizing proves the bound with this constant.

Removing all primes with $`B_p>0`$ and using (1) for the remaining bits gives $`C(V)\le 4 D_B C_0`$. Independence of $`D_B`$ now yields

```math
\Pr(C(V)>u)\ll 1/u,\qquad
\Pr(L(V)\le z)\ll z,\qquad L(V)>0\ \text{almost surely}.
\qquad\text{(5)}
```

## 4. The matching lower bound

For an integer $`j`$ let $`\mathcal P_j=\{p:p>P_0,\ \log p\le e^j\}`$, with $`P_0`$ a sufficiently large fixed constant. Put

```math
N_j=\#\{p\in\mathcal P_j:V_p>0\},\qquad
H_j=(\log 2)N_j-j,\qquad d_*=2\log 2-1.
```

For a large level $`w`$ consider the integers $`|j-w/d_*|\le\sqrt w`$. Let $`\mathcal A_j`$ be the event that

```math
w\le H_j\le w+1,\quad
V_p\le1\ (p\in\mathcal P_j),\quad
\sum_{p\in\mathcal P_j}V_p\log p\le C e^j,
\qquad\text{(6)}
```

for a fixed large $`C`$. We show $`\Pr(\bigcup_j\mathcal A_j)\gg e^{-w}`$.

Let $`\Lambda_j=\sum_{\mathcal P_j}1/p=j+O_{P_0}(1)`$. On squarefree configurations in $`\mathcal P_j`$ the geometric law agrees with the independent Poisson law of means $`1/p`$ up to the factor $`\prod_{p\in\mathcal P_j}(1-1/p)e^{1/p}\asymp1`$. In turn, changing the Poisson means to $`2/p`$ gives an inverse likelihood ratio $`\exp(\Lambda_j-(\log2)N_j)\asymp_{P_0} e^{-w}`$ on (6). Under these doubled means, the total number of labels has law $`\mathrm{Pois}(2\Lambda_j)`$. The strip contains at least one integer count $`k`$ with $`k=2\Lambda_j+O_{P_0}(\sqrt j)`$, of probability $`\gg_{P_0} j^{-1/2}`$ by Stirling.

Given this count, the labels are independent with probabilities $`1/(p\Lambda_j)`$. The probability of a repetition is at most $`\binom{k}{2}\Lambda_j^{-2}\sum_{p>P_0}p^{-2}<1/4`$ for large $`P_0`$ and all sufficiently large $`w`$. The expected total of their logs is $`(k/\Lambda_j)\sum_{p\in\mathcal P_j}(\log p)/p\ll e^j`$, so a sufficiently large $`C`$ makes the remaining failure probability at most $`1/4`$. Thus $`\Pr(\mathcal A_j)\gg e^{-w}/\sqrt w`$ and the number of successes has expectation $`\gg e^{-w}`$.

Under the original geometric law, conditional on $`\mathcal A_j`$, a further success at $`j+h`$ requires at least $`(h-1)/\log2`$ newly present primes. Their count is an independent Bernoulli sum of mean $`h+O(1)`$, so this conditional probability is $`O(e^{-c h})`$ by the exponential moment bound. The second moment of the number of successes is therefore $`O(1)`$ times its first moment. Cauchy–Schwarz proves the desired union bound from below.

On a success, the part supported on $`\mathcal P_j`$ has $`2^{N_j}`$ divisors and all their logs lie in $`[0,C e^j]`$. Its $`L`$ is at most $`(Ce^j+b)/(b2^{N_j})\ll e^{-w}`$. Adding all other prime powers can only decrease $`L`$. Choosing $`w=\log(C'/z)`$ for a large fixed $`C'`$ proves

```math
\Pr(L(V)\le z)\gg z
\qquad\text{(7)}
```

for small $`z`$, hence for $`0<z<1`$ by monotonicity.

## 5. Denseness of the signed sums in the prime model

We record a self-contained fact to ensure **strict** decrease in the continuity argument. Almost surely, even after removing any finite set of primes,

```math
\left\{\sum_p s_p\log p:\ s_p\in\{-1,0,1\},\ s_p=0\text{ unless }V_p\ge1,\ \#\mathrm{supp}\,s<\infty\right\}
\quad\text{is dense in }\mathbb R .
\qquad\text{(8)}
```

It suffices to prove this using disjoint blocks of Poisson labels of means $`1/p`$. Indeed the discrepancy between the presence probabilities $`1/p`$ and $`1-e^{-1/p}`$ is $`O(p^{-2})`$, and repeat probabilities are likewise summable. Couple independently to agree outside finitely many primes almost surely.

Fix any bounded nonempty open interval $`I`$. For large positive integers $`m`$, take the block of shells $`m\le j<J=20m`$ as defined in Section 2. Count and order labels now from the largest shell **downward**: a label of depth $`\ell=J-j-1`$ has log in $`(e^{J-\ell-1},e^{J-\ell}]`$. Conditional on shell counts, reverse depth order has the same independence within and across shells. There is a probability bounded below independently of $`m`$ of the following count restrictions, with $`a=0.98`$ and some fixed $`C`$:
* there are exactly two labels in the largest shell and the total of the logs in the other shells is at most $`e^J/100`$, as guaranteed by their counts;
* for every $`1\le h\le J-m`$, the number of labels of depth $`<h`$ is at least $`ah-C`$.

Indeed prescribe the two labels and a fixed number $`B`$ of subsequent empty shells. For the remaining shells, with probability at least $`1/2`$ every reverse prefix of length $`u`$ has count between $`au-C_0`$ and $`2u+C_0`$ by the Poisson exponential bounds summed over $`u`$, taking $`C_0`$ large independently of $`B`$ and using that all means tend uniformly to one. Take $`B`$ so large that $`\sum_{\ell>B}(2\ell+C_0)e^{-\ell}<1/100`$ and then enlarge $`C`$ to handle the initial gap. The prescribed counts have positive probability bounded away from zero for these fixed choices.

Given such counts, put $`k`$ for the total and $`\ell_i`$ for the depth of label $`i`$ in this ordering. We have $`\ell_i\le(i+C)/a`$ and $`k\ge a(19/20)J-C`$, so $`3^{-k}\ll e^{-J}`$ since $`a(19/20)\log3>1`$. Given the labels, let $`Z`$ be the probability over independent uniform ternary signs that the signed log sum belongs to $`I`$. With expectation now over labels we have

```math
\mathbb E Z\gg_I e^{-J},\qquad \mathbb E Z^2\ll_I e^{-2J}.
\qquad\text{(9)}
```

For the first bound use signs $`+,-`$ at the top two labels, let the second log lie between $`0.55e^J`$ and $`0.60e^J`$, and prescribe the first log in an interval of length $`|I|`$ making the target hold. This interval is well inside the top shell regardless of the remaining sum. The prime number theorem with classical remainder and partial summation give probability $`\gg_I e^{-J}`$ for that first log, uniformly in the target, and a positive constant for the second-log range.

For the second bound, use two independent sign rows and columns in the ternary square. With first nonzero index $`i`$ and first subsequent independent index $`l`$, the sign probability of the schedule is $`\ll 3^{-i-l}`$: initial zeros cost $`1/9`$ each and each skipped parallel column costs at most $`1/3`$. The two pivot logs lie in intervals of bounded length given the other labels, so their joint cost is $`\ll_I e^{-2J+\ell_i+\ell_l}`$ by (2). Summing is valid because $`\log3>1/a`$. With just the first pivot and rank one, the corresponding costs are $`\ll3^{-i-k}`$ and $`\ll_I e^{-J+\ell_i}`$; with rank zero the probability is $`3^{-2k}`$. This proves (9).

Cauchy–Schwarz gives a uniformly positive conditional chance that $`Z>0`$, hence also a uniformly positive unconditional chance. Take $`m`$ through powers of 20, so these successes are independent across blocks. Almost surely the target is reached in infinitely many blocks. Intersect over rational intervals to prove (8).

## 6. Absence of atoms

Fix a finite set of primes $`\mathcal P`$ and first sample all exponents outside $`\mathcal P`$. Almost surely (8) holds there and $`L`$ of the outside vector is positive by (5) and monotonicity under adjoining a new prime power. We claim that on binary choices for the primes in $`\mathcal P`$, the limiting $`L`$ is strictly decreasing under inclusion.

Indeed add a prime $`p`$ currently absent. By (8) we may fix a finite core $`D`$ of the old primes, with their full exponents, and divisors $`d,e\mid D`$ satisfying

```math
|\log d-\log(pe)|<b/2.
```

For any truncation containing the core, write the old part as $`Dm`$, $`(D,m)=1`$. The set $`\mathcal U(Dm)`$ and its translate by $`\log p`$ overlap in a set containing all translates, by $`\log f`$ for $`f\mid m`$, of one common interval of length $`b/2`$. The length of their union is at least $`|\mathcal U(m)|/2`$ for these shorter intervals, since doubling an interval's length covers it by two translates of the shorter interval. Consequently

```math
L(Dm)-L(pDm)\ge \frac{L(m)}{4\tau(D)}.
```

Here $`L(m)\ge L(Dm)`$, and the old limiting value is positive even after adjoining the other chosen primes in $`\mathcal P`$, since adjoining a finite coprime factor $`a`$ reduces $`L`$ by at most a factor $`\tau(a)`$. This proves strict decrease.

For a fixed real $`z`$, conditional on the outside and on all $`V_p\le1`$ in $`\mathcal P`$, the patterns yielding $`L=z`$ form an antichain of subsets. The independent inside bits have probabilities $`1/(p+1)`$. Realize them by independently activating each position with probability $`2/(p+1)`$ and using independent fair bits at the active positions. With $`l`$ active positions the conditional atom is at most $`\binom l{\lfloor l/2\rfloor}2^{-l}\ll(l+1)^{-1/2}`$ by Sperner's theorem. For $`\mathcal P=\{p:P_1<p\le P_2\}`$ and fixed $`P_1`$, $`l\to\infty`$ in probability as $`P_2\to\infty`$. The probability discarded by restricting to binary exponents is at most $`\sum_{p>P_1}p^{-2}`$. Taking the two limits in order proves $`\Pr(L(V)=z)=0`$.

## 7. Transfer to occupied dyadic bins

We include the identification of the distribution to specify the normalization and avoid needing any assertion of uniformity from the existing limiting-distribution theorem. Let $`n`$ be uniform on the integers in $`[1,N]`$, $`X=\log N`$, $`t=\log X`$, and $`R=\exp(X/t^4)`$. For a fixed prime cutoff $`y`$ define $`C_{>y}(n)`$ as the part of (1) having some nonzero $`s_p`$ with $`p>y`$. We first show

```math
\lim_{y\to\infty}\limsup_{N\to\infty}
\Pr(C_{>y}(n)>\varepsilon)=0\qquad(\varepsilon>0).
\qquad\text{(10)}
```

The joint valuation law through $`R`$ is within $`o(1)`$ in total variation of the independent geometric law. Here are details. In either law the $`R`$-smooth part has at most $`2t`$ prime factors with multiplicity with probability $`1-o(1)`$, since the distinct count has mean $`t+O(\log t)`$ and variance $`O(t)`$ by Mertens and the pair divisibility bound $`1/(pq)`$ (total mean rounding error $`\le R/N`$), and the mean excess multiplicity is bounded. For a fixed $`R`$-smooth $`m`$ with $`\Omega(m)\le2t`$, the event that this part equals $`m`$ requires divisibility by $`m`$ and exclusion of the primes through $`R`$ from the quotient. Bonferroni through $`J=2\lceil50t\rceil`$ gives in either law error at most

```math
m^{-1}\frac{(\sum_{p\le R}1/p)^{J+1}}{(J+1)!}.
```

This sums to $`o(1)`$ by Stirling and $`\sum_{m\ {\rm smooth}}1/m\ll X`$. The retained floor errors sum to at most $`(J+1)R^{2t+J}/N=o(1)`$. This proves the claimed total variation estimate. In particular the terms of (10) with support through $`R`$ tend to zero in the stated two-limit sense, since the series (1) is almost surely finite by (5).

It remains to handle masks active at a prime $`>R`$. With probability $`1-o(1)`$ the following all hold:
* $`n\ge\sqrt N`$ and $`n`$ is squarefree above $`R`$;
* the $`R`$-smooth part has log at most $`X/10`$;
* $`\tau(n)\le X^{0.8}`$.

The second claim follows by the expectation bound $`\sum_{p\le R}(\log p)/(p-1)\ll\log R`$, the third from the same distinct-prime variance estimate through $`N`$ and bounded mean excess. For the latter the total mean rounding error is $`\le1`$ and $`\log 2<0.8`$.

Sample two independent uniform divisors of such $`n`$ and write $`s_p`$ for their exponent differences. Then (1) equals $`\tau(n)`$ times the conditional probability of a log difference of magnitude at most $`b`$. If such a difference has some nonzero coefficient above $`R`$, there must be two primes $`p,q>R`$ dividing $`n`$ with different coefficients: otherwise all high coefficients would be the same $`1`$ or $`-1`$, and the high log total exceeds the possible low contribution by at least $`3X/10`$.

Sum over ordered choices of such primes and put $`m=n/(pq)`$. For each fixed divisor pair of $`m`$ and possible coefficients $`\alpha,\beta\in\{-1,0,1\}`$ with $`\alpha\ne\beta`$, the conditions on $`p,q`$ are

```math
pq\le N/m,\qquad \alpha\log p+\beta\log q\in I
```

for an interval $`I`$ of length $`2b`$. There are $`\ll N/(m(\log R)^2)`$ prime pairs uniformly. Indeed divide each log axis above $`\log R`$ into unit cells. A cell starting at $`u`$ costs $`O(e^u/\log R)`$ primes by the prime number theorem. In a product cell with lower corner $`(u,v)`$ the allowed $`u+v`$ is at most $`\log(N/m)`$; for each such sum there are only $`O(1)`$ admissible cells by $`\alpha-\beta\ne0`$. Summing the exponential weights proves the bound.

The restricted divisor pair on $`m`$ is uniform given $`n,p,q`$, and the two prime coefficients are independent of it; we may bound their probabilities by one. Thus averaging the conditional probability of this event over $`n`$ costs at most

```math
\ll \frac{1}{(\log R)^2}\sum_{m\le N}\frac1m\ll t^8/X.
```

Multiplying by the retained $`\tau(n)\le X^{0.8}`$ gives $`o(1)`$, proving (10) by Markov's inequality.

Now fix $`y`$ and write $`n=Dm`$ where $`D`$ is the part at primes through $`y`$. Count occupied bins separately for the translates of the divisor logs of $`D`$ by $`\log f`$ for $`f\mid m`$, and add. After division by $`\tau(n)`$ the excess over $`\tau^+(n)/\tau(n)`$ is at most $`C_{>y}(n)`$: each repeated occupancy across different translates is bounded by the number of cross pairs in the bin, all with a nonzero high coefficient. The separate count after normalization is

```math
\frac1{\tau(m)}\sum_{f\mid m} B_D\left(\left\{\frac{\log f}{b}\right\}\right),
\qquad
B_D(s)=\frac{\#\{\lfloor (\log d)/b+s\rfloor:d\mid D\}}{\tau(D)} .
```

For fixed $`D`$ this is an average of a bounded step function of finitely many jumps. Its circle integral is $`L(D)`$: integrating the number of occupied bins over a uniform shift is integrating the number of shifted integer lattice points in the union of the length-one intervals ending at $`(\log d)/b`$.

The empirical phases for $`f\mid m`$ converge in probability to uniform measure. For each nonzero integer Fourier frequency $`l`$ their coefficient is a product of factors of absolute value at most one. A prime $`p\parallel m`$ with $`\{l(\log p)/b\}\in[1/3,2/3]`$ gives a factor of magnitude at most $`1/2`$ by the binary cosine formula. Such primes $`p>y`$ have divergent reciprocal sum by the prime number theorem applied in fixed-width log intervals, and the number occurring exactly once tends to infinity in probability by first using any fixed finite set of them and the Chinese remainder theorem, then increasing the set. Trigonometric approximation now gives the asserted convergence, including for bounded step functions by continuous upper and lower approximations. Since for fixed $`y`$ the small part $`D`$ converges in law on the discrete integers to $`\prod_{p\le y}p^{V_p}`$, it suffices to test finitely many $`D`$ up to arbitrarily small probability error.

It follows by (10), taking $`N\to\infty`$ and then $`y\to\infty`$, that $`\tau^+(n)/\tau(n)`$ converges in law to $`L(V)`$. Changing which endpoints are included affects at most $`2(v_2(n)+1)`$ occupied bins, since only divisors that are powers of two can move. Here $`v_2(n)`$ is bounded in probability, whereas $`\tau(n)`$ tends to infinity in probability by the distinct-prime count above. Equations (5), (7) and Section 6 prove continuity and the order bounds. [Part II](EXACT-TAIL.md) gives the leading constant.

## Reproducibility

Both parts are analytic. No computational certificate or numerical approximation enters the proof.

## Reviewed companion from the December campaign

Incumbent PROOF §6 already proves atomlessness and lower-tail linear behavior; only full support/strict increase is added. Cold-read §4: normalized product submultiplicativity implies tail widths tend to 1 after removing initial primes; separated divisor logs of tail preserve forced prefix Z_a(D) in limit. Vary ratio of two huge primes via PNT and continuity of overlap yields multiplier densely in [3/4,1], repeated products reach every u∈(0,1). Valid. See [erdos-tenenbaum-dyadic-divisor-continuity](supporting/erdos-tenenbaum-dyadic-divisor-continuity.md).
