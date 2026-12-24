# The continued-fraction criterion for the least divisor multiple modulo one

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r315.md)

## Prior work and what is new

For a fixed real $`\theta`$ put $`m(n)=\min_{d\mid n}\|d\theta\|`$, where the norm is distance to the nearest integer and divisors are positive. Kerner and Tenenbaum, [Math. Proc. Cambridge Philos. Soc. 137 (2004), 255–272](https://doi.org/10.1017/S0305004104007662), [Theorem 1.1 and following example](https://tenenb.perso.math.cnrs.fr/PPP/min%7C%7Ctheta_d%7C%7C.pdf#page=3), proved the normal order below under $`\log q_{j+1}\le(\log q_j)^{1+o(1)}`$ for continued-fraction denominators. Tenenbaum, [*Some of Erdős' unconventional problems in number theory, thirty-four years later*, Erdős Centennial (2013), 651–681, author PDF p. 17, (29)–(30)](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf#page=17), asks for the precise set of reals with that normal order. The point here is the necessary and sufficient criterion, including the borderline. A different criterion describes the standard Gaussian limit.

## Statement

Write $`b=\log 2`$, $`X=\log N`$, $`t=\log X`$, and sample $`n`$ uniformly in $`[1,N]\cap\mathbb N`$, with $`N`$ an integer tending to infinity. Write $`\tau,\omega,\Omega`$ for the number of divisors, distinct prime factors, and prime factors with multiplicity. All logarithms are natural. In (1), $`-\log m(n)/\log\tau(n)`$ for $`n\ge2`$ must converge to one in probability under this sampling, equivalently with a density-zero exceptional set for each fixed tolerance. Use $`-\log 0=+\infty`$.

**Theorem.** The assertion

```math
m(n)=\tau(n)^{-1+o(1)}\qquad\text{in natural density}
\qquad\text{(1)}
```

holds if and only if $`\theta`$ is irrational and its successive convergent denominators satisfy

```math
\limsup_{j\to\infty}\frac{\log\log q_{j+1}}{\log q_j}\le\frac1b .
\qquad\text{(2)}
```

Moreover

```math
\frac{-\log m(n)-bt}{b\sqrt t}\ \xrightarrow{\ d\ }\ \mathcal N(0,1)
\qquad\text{(3)}
```

if and only if $`\theta`$ is irrational and

```math
\frac{\log q_j-b\log\log q_{j+1}}{\sqrt{\log\log q_{j+1}}}\longrightarrow+\infty .
\qquad\text{(4)}
```

The implication in the sentence immediately after (30) of the [author's survey PDF](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf#page=17), also in [arXiv:1908.00488v1](https://arxiv.org/pdf/1908.00488v1#page=17), appears reversed. For the displayed exponent $`(1-\varepsilon)/\log 2`$, that restriction **is sufficient**. With $`1+\varepsilon`$ instead, the analogous restriction is not sufficient. The example in the 2004 paper uses very small $`q_j`$ relative to $`q_{j+1}`$, consistent with (2). We explain the obstruction directly below.

The main estimate is the following. For every fixed irrational $`\theta`$, let $`q=q(N)`$ be the last convergent denominator at most

```math
Z=\exp(X/t^6).
```

Then with probability tending to one, for an absolute $`C`$,

```math
\boxed{\quad
\min\{\log q,\log\tau(n)\}-C\log t
\ \le\ -\log m(n)\ \le\ \log\tau(n)+C\log t .
\quad}
\qquad\text{(5)}
```

In particular the upper bound on $`-\log m`$ needs no irrationality measure at all.

### Deducing the theorem

The standard Erdős–Kac theorem gives $`(\omega(n)-t)/\sqrt t\Rightarrow\mathcal N(0,1)`$. Also

```math
0\le\log\tau(n)-b\omega(n)\le b(\Omega(n)-\omega(n)),\qquad
\mathbb E(\Omega-\omega)\le\sum_p\sum_{a\ge2}p^{-a}<\infty.
```

Thus $`\log\tau(n)=bt+O_{\mathbb P}(\sqrt t)`$ and its standardized fluctuations are Gaussian. If $`q=q_j`$, then $`s=\log\log q_{j+1}\ge t-6\log t`$. Under (2), $`\log q\ge (b-o(1))t`$, proving (1) from (5); under (4), $`(\log q-bt)/\sqrt t\to+\infty`$, proving (3).

Rational $`\theta`$ have $`m(n)=0`$ on a positive density of integers. For irrational $`\theta`$ take $`N=\lfloor q_{j+1}/2\rfloor`$. If $`q_j\nmid n`$, then $`q_j\nmid d`$ for every $`d\mid n`$, so comparison with the convergent gives $`m(n)\ge 1/(2q_j)`$. The exceptional probability is at most $`1/q_j`$. Here $`t=\log\log q_{j+1}+o(1)`$. If (2) fails, this forces $`-\log m(n)\le(b-c)t`$ with probability tending to one on a subsequence for some $`c>0`$. If (4) fails, the standardized variable in (3) is bounded above by a fixed constant with probability tending to one on a subsequence. These are the two required contradictions. This obstruction uses the idea of the example following Kerner and Tenenbaum's Theorem 1.1; the weaker exclusion $`q_j\nmid n`$ suffices here even for composite $`q_j`$. For instance the exponent $`(1+\varepsilon)/b`$ would allow continued fractions with $`\log q_{j+1}\sim q_j^{(1+\varepsilon/2)/b}`$, obtained by choosing the next partial quotient, violating (2).

## 1. The lower bound for the minimum

We give the sieve details because the exceptional set of multiples of convergent denominators matters. Write $`w(d)=2^{-\Omega(d)}`$. For $`D\ge2`$, let $`a/v`$ be the last convergent with $`v\le D^{4/5}`$, let $`v'`$ be the following denominator, and put

```math
\mathcal D(D,\eta)=\{D\le d<2D:\ \|d\theta\|\le\eta,\ v\nmid d\},\quad 0<\eta<1/4.
```

We claim uniformly

```math
\begin{aligned}
|\mathcal D(D,\eta)|&\ll D(\eta+D^{-1/20}),\\
\sum_{d\in\mathcal D(D,\eta)}w(d)
&\ll \frac{t^2 D}{\sqrt{\log D}}(\eta+D^{-1/20})\qquad(X^{100}\le D\le N),\\
\sum_{d\le U}w(d)&\ll \frac{t^2 U}{\sqrt{1+\log U}}\qquad(1\le U\le N).
\end{aligned}
\qquad\text{(6)}
```

For the weighted estimates, on a dyadic interval of scale $`D\le N`$ use the upper bound $`\prod_{p\le z,\,p\nmid v}(1-\tfrac12 1_{p\mid d})`$, with $`z=D^{1/(20000t)}`$, expanded by Bonferroni through the even order $`J=2\lceil50t\rceil`$. This is an upper bound, for instance by independent thinning of the eligible prime divisors with probability $`1/2`$. At most $`D^{1/100}`$ squarefree moduli $`r\le z^J`$ occur, all coprime to $`v`$, and each coefficient has modulus at most one. The corresponding density sum (replace $`1_{r\mid d}`$ by $`1/r`$) is at most

```math
\prod_{p\le z,\,p\nmid v}(1-1/(2p))
 +\frac{(\tfrac12\sum_{p\le z}1/p)^{J+1}}{(J+1)!}
 \ll \frac{t^2}{\sqrt{1+\log D}} .
```

Indeed the error is $`\ll e^{-10t}`$ by Mertens' estimate, and the product is $`\ll (1+\log z)^{-1/2}v/\phi(v)`$ with $`v/\phi(v)\ll 1+\log\log(3v)\ll t`$. The same argument with no omitted primes on $`[1,U]`$ at scale $`U`$ gives the last estimate in (6) by counting multiples with error $`O(1)`$ each (bounded $`U`$ is trivial).

Write $`\beta=\theta-a/v`$, so $`|\beta|\le1/(vv')`$.

* If $`v>D^{1/5}`$, we may enlarge the set by dropping $`v\nmid d`$ before applying the sieve. Partition $`[D,2D)`$ into intervals of lengths comparable with $`D^{9/10}`$. On each, freeze $`d\beta`$ at the left endpoint, with error $`O(D^{-1/10})`$. For multiples of any of the $`r`$ above, $`ad/v`$ visits the full grid once per $`v`$ terms. Enlarging and shrinking the target by the freezing error (allowing the empty interval), the count in this enlarged set over all pieces is

```math
2\eta D/r+O(D^{9/10}+D/v+D^{1/10}v)=2\eta D/r+O(D^{9/10}).
```

Thus the total weighted error is $`O(D^{91/100})`$, absorbed by (6); $`r=1`$ gives the raw count.

* If $`v\le D^{1/5}`$, partition into intervals of lengths comparable with $`D^{3/5}`$. Now $`T=Dv|\beta|\le D^{1/5}`$, and on an interval with left endpoint $`x`$, a hit requires a nonzero residue $`ad\bmod v`$ corresponding to an integer $`\ell\not\equiv0\bmod v`$ with

```math
|v\beta x-\ell|\le u:=v\eta+C_0D^{-1/5}
```

for some absolute $`C_0`$. If $`u\ge1/8`$, this allows $`O(u)`$ residues per interval. If $`u<1/8`$, at most one is allowed, and if any occur then $`2T\ge1-u`$. In this case there are $`O(T)`$ possible integers $`\ell`$, each accounting for intervals of total length $`\ll Du/T+D^{3/5}\ll Du/T`$. Thus in either case the sum of interval lengths times numbers of allowed residues is $`\ll Du`$. Within each allowed residue, the raw count on an interval of length $`H`$ is $`H/v+O(1)`$; with the sieve it is bounded by

```math
\ll \frac{Ht^2}{v\sqrt{\log D}}+O(D^{1/100})
```

by the Chinese remainder theorem, since $`(r,v)=1`$. Here $`H/v\gg D^{2/5}`$, so the error is harmless. Summing proves (6).

We can discard the requirement $`v\nmid d`$ in the application at arbitrarily small probability cost by *deleting integers $`n`$*, not individual near-hits. Indeed, for all dyadic $`D\ge D_0`$, the chosen $`v`$ is among a tail of the convergent denominators. The probability that any of those divides $`n`$ is bounded by the reciprocal tail sum, tending to zero as $`D_0\to\infty`$ by Fibonacci growth.

Restrict to $`t/2\le\Omega(n)\le2t`$, an event of probability $`1-o(1)`$. For $`D<X^{100}`$, the probability of any near-hit with $`\eta\le2^{-t/2}`$ is negligible: each $`d`$ divides $`n`$ with probability at most $`1/d`$, so summing the first estimate in (6) for dyadic $`D_0\le D<X^{100}`$ costs $`\ll t2^{-t/2}+D_0^{-1/20}`$, in addition to the reciprocal tail. For fixed $`d< D_0`$ there is eventually no hit by irrationality. Here $`D_0`$ is dyadic and goes to infinity after $`N`$.

For each integer $`k`$ in the indicated range set $`\eta_k=t^{-10}2^{-k}`$. Writing $`n=dm`$ and using complete multiplicativity of $`w`$, the probability of a hit from a dyadic $`D\ge X^{100}`$ with $`\Omega(n)=k`$ and $`v\nmid d`$ is at most

```math
\frac{2^k}{N}\sum_{d\in\mathcal D(D,\eta_k)}w(d)\sum_{m\le N/D}w(m)
\ll
\frac{t^4 2^k(\eta_k+D^{-1/20})}{\sqrt{\log D}\sqrt{1+\log(N/D)}}.
```

The sum of the reciprocal square-root products over dyadic $`2\le D\le N`$ is bounded absolutely (split at $`\sqrt N`$). Since $`2^k\le X^{2b}`$, the total over $`k`$ and $`D`$ is $`O(t^5(t^{-10}+X^{2b-5}))=o(1)`$. It follows that with probability tending to one

```math
m(n)\ge t^{-10}2^{-\Omega(n)} .
```

As $`\Omega-\omega\le\log t`$ with probability tending to one, this proves the right-hand inequality of (5).

## 2. A supply of independent primes

Use three disjoint ranges, for ordinary primes, tag primes and pivot primes, respectively:

```math
\begin{split}
\mathcal I_0&=[\exp(t^3),\exp(X^{1/2})),\\
\mathcal I_1&=[\exp(X^{1/2}),\exp(X/t^8)],\\
\mathcal I_2&=[\exp(X/t^5),\exp(X/t^4)] .
\end{split}
```

For the last range keep only whole dyadic blocks $`[W,2W)`$ contained in it. For large $`N`$ these cuts are ordered. Mertens' estimate gives reciprocal prime masses

```math
L_0=t/2-3\log t+o(1),\quad L_1=t/2-8\log t+o(1),\quad
L_2=\log t+o(1).
```

The set of primes from these ranges dividing $`n`$ is within $`o(1)`$ in total variation of independent Poisson multiplicities with means $`1/p`$ (multiplicities above one have negligible probability). Here is a direct verification. Let $`R=\exp(X/t^4)`$, $`L=\sum L_i`$, and compare first with independent Bernoulli variables of means $`1/p`$. Both laws have probability $`o(1)`$ of more than $`10t`$ selected primes, by the factorial moment bound $`L^k/k!`$ at $`k=\lceil 10t\rceil`$. For a prescribed set of size $`k\le10t`$, expand the exclusion of all remaining primes through order $`J=2\lceil50t\rceil`$. Summed over these sets, the combined absolute remainders in both laws are at most $`2L^{k+J+1}/(k!(J+1)!)`$. The differences of included terms total at most $`\sum_{j=0}^J R^{k+j}/N`$ by counting multiples. Summing in $`k`$ gives $`o(1)`$; finally the Bernoulli–Poisson change costs $`O(\sum_{p\ge\exp(t^3)}p^{-2})`$.

Thus conditionally on the three Poisson counts, use independent ordered samples within each range, with probabilities $`1/(pL_i)`$. With probability tending to one the first two counts $`s,r`$ each lie between $`t/4`$ and $`t`$, and at least one pivot is present; let $`P`$ be the first pivot prime. Write $`K=s+r`$. Denote the first $`K`$ labels (ordinary and tag) by $`p_i`$, and set $`M_S=\prod_{i\in S}p_i`$ for each subset of their indices. Then

```math
M_S\le Y:=\exp(2X/t^7).
```

We work conditionally, uniformly over these counts, ignoring the $`o(1)`$ possibility of repeated labels on transfer back. Every $`M_S`$ and $`P M_S`$ is a divisor on the event of distinct labels and matched sets.

For the actual $`n`$, $`\log\tau(n)=bK+O(\log t)`$ with probability tending to one. Indeed, primes up to $`N`$ outside $`\mathcal I_0\cup\mathcal I_1`$ have reciprocal sum $`11\log t+O(1)`$, and the count dividing $`n`$ has variance at most this sum plus $`O(1)`$: use $`\Pr(p\ell\mid n)\le1/(p\ell)`$ for distinct primes and a mean error at most $`\pi(N)/N`$ in replacing floors. Chebyshev and the preceding bound on $`\Omega-\omega`$ give the assertion.

Take $`a/q`$ as in (5), so $`|\theta-a/q|\le 1/(qZ)`$. Set

```math
\rho=t^5\max(2^{-K},1/q).
```

We shall find a sampled divisor with distance at most $`\rho`$ with probability tending to one. If $`\rho\ge1/2`$ take the divisor $`1`$; otherwise we may assume $`\rho<1/2`$, and always have $`\rho\ge X^{-2}`$. This will give the left-hand inequality of (5).

## 3. Small denominator: $`q\le X^{100}`$

All sampled primes are coprime to $`q`$. Conditionally on the counts we can replace the tag residues by independent uniform units modulo $`q`$ at total variation cost $`o(1)`$. In fact for the tag range $`q\le(\log p)^{200}`$, so Siegel–Walfisz in its arbitrary log-saving form, followed by partial summation with weight $`1/p`$, gives an error $`O(X^{-200})`$ per reduced residue for its single-draw probability (choose the saving exponent, for example, $`500`$). This is summable over the at most $`X^{100}`$ classes and $`t`$ draws. For an ordinary draw we need only the bound $`O(1/\phi(q))`$ per class. It follows by partial summation from Brun–Titchmarsh, since $`\log q\le100t`$ whereas $`\log p\ge t^3`$.

Let $`\mu`$ be the fraction of units $`u`$ with $`\|au/q\|\le\rho/2`$. We have

```math
\mu\gg \rho/t .
```

Indeed $`q\rho\ge t^5`$, and by the prime number theorem there are $`\gg q\rho/\log(q\rho)`$ primes between $`q\rho/4`$ and $`q\rho/2`$, of which only $`O(t)`$ can divide $`q`$. Multiplication by $`a`$ permutes the units. A successful $`M_S`$ for this test satisfies $`\|\theta M_S\|\le\rho`$, since the approximation error is at most $`Y/(qZ)`$.

Use all $`B=(2^r-1)2^s`$ subsets with nonempty tag part. Each succeeds with probability $`\mu`$. Two with different tag parts have independent uniform products modulo $`q`$ conditional on all ordinary primes: use a tag in the symmetric difference and another tag from the set not containing it, fixing every other tag. The resulting triangular system is invertible in the unit group, including when one tag set contains the other.

If the tag parts agree but the ordinary parts differ, use an ordinary prime in just one of the two. Conditional on all other ordinary primes, their shared tag product is uniform; after fixing it, the private ordinary prime has success probability $`O(\mu)`$ for its test, while the test not using that prime has probability $`\mu`$ over the shared tag product. Thus joint success has probability $`O(\mu^2)`$. The relative variance of the total successes is therefore

```math
\ll (B\mu)^{-1}+(2^r-1)^{-1}=o(1),
```

since $`2^K\rho\ge t^5`$. This proves the assertion for small $`q`$.

## 4. Large denominator: $`q>X^{100}`$

Here we include the **same** pivot $`P`$ in all products, and take every nonempty subset of ordinary and tag labels. Write $`e(u)=e^{2\pi i u}`$. For a nonempty $`S`$ consider $`L=h M_S`$ for $`0<|h|\le X^8`$; also consider

```math
L=hM_S+h'M_{S'}
```

for distinct nonempty subsets and $`0<|h|,|h'|\le X^8`$. We show, uniformly,

```math
\big|\mathbb E e(\theta P L)\big|\ll X^{-15}.
\qquad\text{(7)}
```

For any fixed collection of the $`K`$ independent labels its product $`A`$ satisfies

```math
\Pr(A=m)\le X^3/m .
```

For $`k`$ chosen labels, any given integer occurs in at most $`k!`$ orders, each of probability at most $`(4/t)^k/m`$ if using just $`L_i\ge t/4`$. More precisely $`L_i\ge(2/5)t`$ for $`i=0,1`$ and all large $`t`$, so by Stirling's bound $`k!((2/5)t)^{-k}\le X^3`$ for $`0\le k\le2t`$ (or check the two endpoints by log convexity). The empty product is allowed.

In the two-subset case interchange the subsets if needed so $`S\setminus S'`$ is nonempty. Write $`L=hAB+h'AC`$ where $`A`$ is the common product, $`B`$ the nonempty private product and $`C`$ the other private product. These are independent. For one subset take $`A=1`$, $`B=M_S`$, with the second term omitted. Conditional on $`A,C`$, the event $`L\equiv v\bmod q`$ either is impossible or requires $`B`$ to lie in a single residue class modulo $`q/(hA,q)`$. Since $`B\ge\exp(t^3)`$, summing the product atom bound in this progression gives

```math
\Pr(L\equiv v\bmod q\mid A,C)
\ll X^3\left(e^{-t^3}+\frac{(1+\log Y)(hA,q)}q\right).
```

Also

```math
\mathbb E(hA,q)\le |h|\sum_{d\mid q}d\,\Pr(d\mid A)
\le |h|X^3(1+\log Y)\tau(q).
```

Consequently, by $`\tau(q)\le2\sqrt q`$,

```math
\max_v\Pr(L\equiv v\bmod q)
\ll X^3e^{-t^3}+ X^{16}\tau(q)/q\ll X^{-34}.
\qquad\text{(8)}
```

Condition further on the dyadic block $`[W,2W)`$ of $`P`$. Each prime in it has conditional mass $`O(X/W)`$ by the prime number theorem. Cauchy–Schwarz, extending a nonnegative sum to **all integers** in that block, gives for an independent copy $`L'`$,

```math
\begin{aligned}
|\mathbb E e(\theta P L)|^2
&\ll \frac XW\sum_{W\le u<2W}\left|\mathbb E_L e(\theta u L)\right|^2\\
&\ll X\,\mathbb E_{L,L'}\min\!\left(1,\frac{1}{W\|\theta(L-L')\|}\right).
\end{aligned}
```

Use the value one at zero. Since $`|L-L'|\le4X^8Y=o(Z)`$, the norm is at least $`1/(2q)`$ whenever $`q\nmid L-L'`$. The exceptional probability is $`O(X^{-34})`$ by (8), and $`q/W\le Z/\exp(X/t^5)`$ is smaller than every fixed negative power of $`X`$. This proves (7), also after averaging over pivot blocks.

Finally take the periodic tent $`f(u)=(1-\|u\|/\rho)_+`$. Its Fourier coefficients are nonnegative, have sum one, have constant term $`\rho`$, and have total tail $`O(1/(\rho X^8))=O(X^{-6})`$ past $`X^8`$ by the squared-sinc formula. Thus (7) gives

```math
\begin{split}
\mathbb E f(\theta P M_S)&=\rho+O(X^{-6}),\\
\mathbb E f(\theta P M_S) f(\theta P M_{S'})&=\rho^2+O(X^{-6})\qquad(S\ne S').
\end{split}
```

Use $`f^2\le f`$ on the diagonal. The sum over the $`2^K-1`$ nonempty subsets has relative variance

```math
O((2^K\rho)^{-1}+X^{-6}/\rho^2)=o(1).
```

It is therefore positive with probability tending to one. This proves (5) and the two criteria.

The proof uses standard Mertens estimates, the prime number theorem, Siegel–Walfisz, Brun–Titchmarsh and Erdős–Kac, but no hypothesis on zeros of $`L`$-functions. Neither the implied starting point nor the exceptional probabilities in the universal lower bound need be uniform over irrational $`\theta`$.
