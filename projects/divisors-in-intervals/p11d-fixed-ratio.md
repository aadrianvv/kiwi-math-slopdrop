# Exact multiplicities of divisors in fixed-ratio intervals

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r214.md)

**Statement.** Fix $`w>0`$. We give a phase-dependent asymptotic for the proportion of integers with exactly $`r`$ divisors in $`(y,e^w y]`$, for every fixed positive integer $`r`$. The phase is the fractional part of the base-two logarithm of $`\log y`$. Part I below treats natural density. [Part II](supporting/fixed-ratio/finite-counts.md) treats the count up to $`x`$, uniformly as $`T=\min(y,x/y)\to\infty`$, with the phase taken at $`T`$. It includes the transition where the target for a divisor approaches that for its complement. For a hit, the correction to the separated-target profile is strictly negative at every finite value of $`\log(x/y^2)`$.

## Part I. Natural densities

For $`w>0`$ put

```math
D(n;y,w)=\#\{d\mid n:y<d\le e^w y\}.
```

For $`r\ge1`$ let $`\varepsilon_r(y,w)`$ be the natural density of integers with $`D(n;y,w)=r`$ and let $`\varepsilon_+(y,w)`$ denote the density with $`D(n;y,w)>0`$. Write

```math
b=\log 2,\qquad \eta=1-\frac{1+\log b}{b}=0.08607\ldots,\qquad
\log_{(2)} x=\frac{\log x}{b}.
```

**Theorem.** For every fixed $`w>0`$ there are continuous strictly positive one-periodic functions $`F_+,F_1,F_2,\ldots`$ such that, for $`\alpha=+`$ or any fixed positive integer,

```math
\boxed{\displaystyle
\varepsilon_\alpha(y,w)=
\frac{F_\alpha(\log_{(2)}\log y)+o(1)}
     {(\log y)^\eta(\log\log y)^{3/2}}
\qquad(y\to\infty).
}
\qquad\text{(1)}
```

The functions depend on $`w`$. Their formulas are given in §7 in terms of two one-sided conditioned Poisson walks, a subsum density and a compound Poisson law. One has $`F_+=\sum_{r\ge1}F_r`$, uniformly. In particular the conditional law of $`D`$ given $`D>0`$ is asymptotic in total variation to the vector $`(F_r/F_+)_{r\ge1}`$ at the indicated phase.

**Scope.** A periodic function here may be constant. In the dyadic case the Hall–Tenenbaum question about a positive limit of the proportion with exactly $`r`$ divisors reduces to constancy of the explicit function $`F_r/F_+`$. We do **not** prove constancy or nonconstancy. We obtain convergence along every convergent phase and the full continuous family of subsequential laws. Neither part takes $`w`$ varying with $`y`$.

## Prior work and what is new

[Ford, *The distribution of integers with a divisor in a given interval*, Annals of Mathematics 168 (2008), 367–433](https://arxiv.org/pdf/math/0401223), in Corollaries [2](https://arxiv.org/pdf/math/0401223#page=6) and [7](https://arxiv.org/pdf/math/0401223#page=10), gives the two-sided order in (1). We use it to infer strict positivity. Ford's [§1.6(i),(iii),(iv)](https://arxiv.org/pdf/math/0401223#page=14) asks for asymptotics, complementary-range estimates and explicit dependence on multiplicity. It records the Hall–Tenenbaum conjecture for $`r\ge2`$ in the dyadic case. For the singleton question see [Tenenbaum, p. 18](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf#page=18). The [Ford–Tenenbaum near-uniqueness transition](https://arxiv.org/pdf/math/0607460#page=1) concerns a different range.

[Sawhney, joint work with Green, Oberwolfach Report 51/2025, pp. 2725–2727](https://publications.mfo.de/bitstream/handle/mfo/4400/OWR_2025_51.pdf?sequence=1#page=25) announces a log-periodic asymptotic for the multiplication table and an analogous hit asymptotic for a divisor between $`\sqrt{x}/2`$ and $`\sqrt{x}`$ in integers up to $`x`$. Neither result is claimed here. [Green–Sawhney's permutation paper](https://arxiv.org/abs/2604.28116) develops the tilted walk, its two end measures, binary ranks and Poisson approximation in that model. The method here is closely related. The distinction is the marked count for **exact multiplicities** of integer divisors at arbitrary fixed ratios, including both marks of a complementary pair in Part II.

[Ford–Gabdullin–Pratt, Theorem 1.1](https://arxiv.org/pdf/2611.15534#page=1) give the order of the dyadic count with **at least** $`r`$ divisors over a growing range of $`r`$. Their bound already implies the order in $`r`$ of the corresponding upper tail in the dyadic limiting profiles. We claim neither that order nor a growing-$`r`$ theorem. A two-sided estimate for the cumulative count does not by differencing yield coefficients for exact counts.

**Method.** The random walk behind Ford's order matters at both ends. A change of measure centers the count of prime factors on the scale of doubling their logarithms. A large maximum is uniformly penalized, leaving bridges with bounded endpoints under a bounded ceiling. Their interiors are sparse enough to separate collisions into two kinds: small prime factors supply local multiplicities, and large prime factors generate a Poisson process conditional on a random environment. We prove this last step by a pivot and rank calculation with binary subset assignments.

## 1. The shell model

Set $`X=\log y`$, and choose an integer $`J`$ with

```math
\theta_J=X/2^J\in[1/4,1/2].
```

For large $`J`$, $`X+w<2^J`$. The divisor count has exactly the natural-density law obtained by using independent geometric valuations $`\Pr(V_p\ge h)=p^{-h}`$ up through $`\log p\le2^J`$. Indeed finitely many divisibility conditions suffice, and the Chinese remainder theorem gives their joint law.

Separate the prime 2. For every odd prime $`p`$ use independent counts $`Y_{p,h}`$ with law $`\mathrm{Pois}(1/(hp^h))`$, $`h\ge1`$. Then $`\sum_{h\ge1}hY_{p,h}`$ has the geometric law, by its generating function. Put

```math
B=2^{V_2}\prod_{p>2}p^{\sum_{h\ge2}hY_{p,h}}.
```

This includes even the higher powers at primes beyond our cutoff, which cannot affect any counted divisor. It is finite a.s., and $`\mathbb E B^\rho<\infty`$ for $`0<\rho<1/2`$, by summing $`\sum_{p>2,h\ge2}(p^{\rho h}-1)/(hp^h)`$.

Group the $`h=1`$ labels in shells $`i=1,\ldots,J`$ with

```math
2^{i-1}<\log p\le 2^i,\qquad
\mu_i=\sum_{\text{shell }i}1/p.
```

The shell counts $`Z_i`$ are independent $`\mathrm{Pois}(\mu_i)`$. Given counts, logarithms of labels are independent with prime probabilities $`1/(p\mu_i)`$, and are kept in sampling order inside each shell. The sampled integer is $`B`$ times the product of labels. Multiple labels for a prime do not distinguish divisors: an upper bound may keep the labels as separate choices, but the exact count below uses genuine divisors.

By the prime number theorem with classical remainder and partial summation (also Ford, Lemma 2.2),

```math
\mu_i=b+O(\exp(-c2^{i/2})).
\qquad\text{(2)}
```

The same error bound holds on any subinterval of the shell for the reciprocal mass compared with $`dv/v`$, $`v=\log p`$. In particular the probability that one log label lies in any interval of length $`L`$ is $`\ll(1+L)2^{-i}`$ uniformly. Each $`\mu_i`$ is positive, for instance by Bertrand's postulate.

Change the count law to independent $`\mathrm{Pois}(1)`$, leaving all conditional laws and $`B`$ unchanged. Use $`\mathbb E,\Pr`$ for this new law. Set

```math
K_j=\sum_{i\le j}Z_i,\quad S_j=K_j-j,\quad S_0=0,\quad M_J=\max_{0\le j\le J}S_j,\quad
W_J=\prod_{i=1}^J e^{b-\mu_i}(\mu_i/b)^{Z_i}.
```

For the event $`E_\alpha`$ of the chosen count ($`+`$ means positive), the exact likelihood formula is

```math
\varepsilon_\alpha(y,w)
=2^{-\eta J}\mathbb E\big[b^{S_J}W_J1_{E_\alpha}\big].
\qquad\text{(3)}
```

Indeed the deterministic exponential per step is $`e^{1-b+\log b}=2^{-\eta}`$.

## 2. Killed bridges

Write $`q_n(a,d)`$ for the probability that a walk of increments $`\mathrm{Pois}(1)-1`$ started at a nonnegative integer $`a`$ stays nonnegative through $`n`$ steps and ends at $`d\ge0`$. We need

```math
q_n(a,d)\ll\frac{(a+1)(d+1)}{(n+1)^{3/2}},\qquad
n^{3/2}q_n(a,d)\longrightarrow
\kappa(a,d)=\frac{a+1}{\sqrt{2\pi}}U_d>0
\qquad\text{(4)}
```

for fixed $`a,d`$ in the limit, where

```math
U_d=\sum_{j=0}^d e^{j+1}\frac{(-(j+1))^{d-j}}{(d-j)!}.
```

For the bound, survival through $`n`$ steps from $`a`$ costs $`O((a+1)/\sqrt{n+1})`$ for either the walk or its negative. In fact the expected overshoot at the first negative step, conditional on crossing from any given integer position, is bounded uniformly: in one direction it is one, and in the other use consecutive Poisson mass ratios $`1/(k+1)`$ beyond the crossing threshold. Optional stopping at that step or $`n`$ shows that the expectation of the nonnegative endpoint on survival, with zero on failure, is at most $`a+O(1)`$. For any small $`c>0`$ the part with endpoint at least $`c\sqrt n`$ thus costs $`O((a+1)/(c\sqrt n))`$. The other part costs at most $`(C c+C/\sqrt n)`$ times survival through $`\lfloor n/2\rfloor`$ steps by the maximum atom bound for the remaining sum, from Stirling. Take $`c`$ small, then $`n`$ large, to make the multiplier at most $`1/3`$; induction proves the survival estimate. Split the path in thirds and use this estimate at both ends, reversing and negating the last segment, and the maximum atom bound for the middle. This proves the uniform bound in (4).

For the limit let $`Q_a(z,u)=\sum_{n,d\ge0}q_n(a,d) z^n u^d`$. The last step gives

```math
(u-ze^{u-1})Q_a(z,u)=u^{a+1}-ze^{-1}Q_a(z,0).
```

Substitute the formal solution $`T=ze^{T-1}`$ with $`T(0)=0`$ to see that $`ze^{-1}Q_a(z,0)=T^{a+1}`$. Expanding the denominator in $`u`$ gives, for $`n\ge0`$,

```math
q_n(a,d)=\sum_{j=0}^d e^{j+1}
 \frac{(-(j+1))^{d-j}}{(d-j)!}
 [z^{n+j+1}]T^{a+1}.
```

Here the numerator term $`u^{a+1}`$ yields only negative powers of $`z`$. Lagrange inversion gives $`[z^N]T^k=(k/N)e^{-N}N^{N-k}/(N-k)!`$ for $`N\ge k`$, asymptotic to $`k/(\sqrt{2\pi}N^{3/2})`$ for fixed $`k\ge1`$. This gives (4); positivity follows by appending a step from zero to $`d`$ to paths ending at zero.

For fixed $`m\ge0`$, $`s\le m`$, write

```math
\mathcal B_J(m,s)=\{M_J\le m,\ S_J=s\}.
```

Reading $`m-S_j`$ backwards shows that $`\Pr(\mathcal B_J(m,s))=q_J(m-s,m)`$. Under this conditioning, any fixed number of initial and final counts converge jointly in total variation to two one-sided sequences, called the bottom and top counts. To specify the law, prescribe $`l`$ initial counts and $`h`$ final counts (the latter read backwards), with centered increment sums $`A`$ and $`C`$, respectively. Check the ceiling on both prescribed pieces, starting at $`0`$ on the left and going backwards from $`s`$ on the right. If admissible, the probability of this prescription tends to its product Poisson probability times

```math
\frac{\kappa(m-s+C,m-A)}{\kappa(m-s,m)}.
\qquad\text{(5)}
```

Indeed insert the middle kernel $`q_{J-l-h}(m-s+C,m-A)`$ and use (4). Its bound gives summable domination for fixed $`l,h`$, polynomial in the prescribed counts times their product probabilities. In particular these formulas define consistent probability laws.

## 3. A summable estimate for both bridge parameters

We prove

```math
J^{3/2}\mathbb E[b^{S_J} W_J 1_{E_+};M_J=m,\ S_J=s]
\ll_w (m+1)(m-s+1)b^m(2b)^{s-m}.
\qquad\text{(6)}
```

This is summable in $`m\ge0`$, $`s\le m`$ since $`b<1<2b`$. It is essential that (6) is at the scale of the desired asymptotic.

Fix counts and $`B`$ and suppose $`S_h=m`$ at some $`0\le h\le J`$, $`S_J=s`$. Define

```math
T_h=1+\log B+\sum_{i\le h}2^{i-h}Z_i,\qquad
V_J^{\rm top}=\sum_{i\le J}2^{(i-J)/2}Z_i .
```

Then

```math
\Pr(E_+\mid (Z_i),B)\ll_w T_h(1+V_J^{\rm top})^2\,2^{s-m}.
\qquad\text{(7)}
```

Indeed the total log available from $`B`$ and labels through $`h`$ is at most $`2^h T_h`$. If this exceeds $`X/2`$, (7) follows from $`2^{s-m}=2^{K_J-K_h+h-J}\ge2^{h-J}`$ and $`X\ge2^{J-2}`$. Otherwise a hit requires a nonempty selection of labels above $`h`$ with sum at least $`X/2`$. If its largest selected shell is $`i`$, the sum is at most $`2^{(i+J)/2}V_J^{\rm top}`$, so $`2^{J-i}\ll (1+V_J^{\rm top})^2`$. For each fixed selection, expose all but one selected label in shell $`i`$. Its log must lie in an interval of length at most $`w+2^h T_h`$, hence has probability $`O_w(2^{h-i}T_h)`$ by (2). Sum over at most $`2^{K_J-K_h}`$ selections. This remains valid for repeated prime names since every genuine divisor has at least one such selection.

Here are the weighted walk details. By (2),

```math
W_J T_h(1+V_J^{\rm top})^2
\ll (1+\log B)\exp\left(\sum_{i=1}^J a_i Z_i\right),
```

with $`a_i\ge0`$ of bounded sum uniformly in $`h,J`$, for instance
$`a_i=|\log(\mu_i/b)|+2^{i-h}1_{\{i\le h\}}+2\cdot2^{(i-J)/2}`$.
Weighting by this exponential replaces $`Z_i`$ by $`Z_i+Z'_i`$, where the $`Z'_i`$ are independent $`\mathrm{Pois}(e^{a_i}-1)`$ independent of the original walk, up to a uniformly bounded total factor $`\exp(\sum_i(e^{a_i}-1))`$. In particular $`H=\sum Z'_i`$ has bounded moments of every fixed order. For fixed added counts, write $`H_h=\sum_{i\le h} Z'_i`$. A shifted path satisfying the ceiling, reaching $`m`$ at $`h`$ and ending at $`s`$, requires the unshifted path through $`h`$ to stay below or at $`m`$ and end at $`m-H_h`$. After $`h`$ the fresh unshifted walk must stay below or at zero and end at $`s-m-(H-H_h)`$. The joint probability is bounded by

```math
q_h(H_h,m)\,q_{J-h}(m-s+H-H_h,0)
\ll
\frac{(1+H)^2(m+1)(m-s+1)}
{(h+1)^{3/2}(J-h+1)^{3/2}} .
```

Average over the added counts and $`B`$, then sum over all possible $`h`$; the convolution of the two displayed powers is $`O((J+1)^{-3/2})`$. Multiplication by $`b^s2^{s-m}`$ proves (6).

We may now work throughout with **fixed** ceiling and endpoint under $`\mathcal B_J(m,s)`$. Exact maxima are recovered by subtraction of the formula for $`\mathcal B_J(m-1,s)`$ when feasible. The same exponential weighting argument without a marked $`h`$ shows

```math
\sup_{J\text{ large}}
\mathbb E\!\left[\exp\left(\sum_i a_iZ_i\right)\mid\mathcal B_J(m,s)\right]<\infty
\qquad\text{(8)}
```

for nonnegative coefficients of uniformly bounded sum, with the bound depending on that sum and $`m,s`$. Indeed use $`q_J(m-s+H,m)`$ in the numerator and (4) in the denominator. This gives uniform integrability of $`W_J`$, even of each fixed power.

## 4. The two ends and the low-prime marks

Hereafter fix $`(m,s)`$ and take $`\mathcal B_J(m,s)`$ as the conditioning. The limiting end counts have law (5). At the bottom, sample actual primes in each shell with the same conditional probabilities as before, and keep $`B`$ independent with its original law. At the top, shell $`i=J-\ell`$ is now called depth $`\ell`$, and its locations $`x=2^{-J}\log p`$ have limiting independent density

```math
\frac1{bx}\quad\text{on }(2^{-\ell-1},2^{-\ell}].
\qquad\text{(9)}
```

Use independent sampling at the two ends given the counts. The weight $`W_J`$ converges jointly with every finite collection of these data to $`W_\infty`$ given by its infinite product on the bottom counts, by (2), (5), (8). Indeed $`\mathbb E Z_i`$ under the conditioning is bounded uniformly in $`i,J`$ by (8), so the tail of the log product vanishes uniformly in $`L^1`$.

We spell out restrictions used for uniform estimates. Put $`d_j=\min(j,J-j)`$. Retain

```math
\begin{aligned}
G_{J,C}:\quad & B\le C,\qquad
Z_i\le C+d_i\quad(1\le i\le J),\\
&S_j\le C-4\log_{(2)}(1+d_j)\quad(0\le j\le J).
\end{aligned}
\qquad\text{(10)}
```

As $`C\to\infty`$ these have probability tending uniformly to one for large $`J`$. Indeed the count restriction follows by (8), with failure probability away from the ends exponentially small in distance to the ends. For the path, (4) gives

```math
\Pr(S_j=m-r\mid\mathcal B_J(m,s))
=\frac{q_j(r,m)q_{J-j}(m-s,r)}{q_J(m-s,m)}
\ll_{m,s}\frac{(1+r)^2}{(1+d_j)^{3/2}}\quad(r\ge0).
```

For $`C\ge0`$ the sum over violations at $`d_j>L`$ is $`O_{m,s}(\sum_{d>L}(1+\log(1+d))^3/(1+d)^{3/2})=o_L(1)`$. The finite end restrictions become automatic for the path as $`C`$ grows at each fixed distance. The same conclusions hold for the limiting end restrictions $`G_C`$, obtained by using the bottom centered walk and the top heights

```math
s-\sum_{0\le\ell<l}(Z^{\rm top}_\ell-1)
```

at distance $`l`$ from the right end. In particular the restriction indicators converge jointly under any coupling agreeing on every fixed end prefix with probability tending to one.

Choose a deterministic $`D=D(J)\to\infty`$ so slowly that $`D<J/3`$ and the first and last $`D`$ counts can be coupled to agree with their limits with probability $`1-o(1)`$. This is possible by (5) and a diagonal choice. Couple their bottom primes identically and their top locations by common quantiles, so that each fixed top location converges in probability. The top point sequences in order of increasing depth, padded by zeros after exhausting the labels **above** $`D`$ in the original indexing, converge in $`\ell^1`$ in probability: the expected tail beyond depth $`l`$ is $`O_{m,s}(2^{-l})`$ by (8). On (10) this tail is deterministically $`O_C((l+1)2^{-l})`$.

Let $`A_D`$ be $`B`$ times the product of the labels in shells through $`D`$, and let $`k=K_J-K_D`$ be the remaining label count. With conditional probability tending to one, these $`k`$ labels have distinct prime names and none divides $`A_D`$: a prime of $`B`$ beyond shell $`D`$ is unlikely as $`B`$ is finite, and by (8) the expected number of repeated pairs there is at most
$`\sum_{i>D}O_{m,s}(e^{-2^{i-1}})`$
by the maximum label atom. We may therefore count **distinct high subsets** paired with **genuine low divisors** even on exceptional configurations, as a surrogate count with the same limiting probabilities. We do not use equality of moments on the exceptional configurations. Under the infinite bottom law, likewise only finitely many repetitions or coincidences with $`B`$ occur almost surely. Thus the ratio

```math
R_D=\tau(A_D)/2^{K_D}
```

stabilizes almost surely there to a positive $`R\le\tau(B)`$, and converges in probability to $`R`$ under the coupling. The exact scale is

```math
\frac{2^k\tau(A_D)}{2^J}=2^s R_D .
\qquad\text{(11)}
```

For a real offset $`v`$ set

```math
n_D(v)=\#\{d\mid A_D:0<v+\log d\le w\},\qquad
L_{a,D}=\frac1{\tau(A_D)}\int_{\mathbb R}\min(n_D(v),a)\,dv
```

for integers $`a\ge0`$. The normalized values lie in $`[0,w]`$. On the infinite bottom sequence they converge to limits $`L_a`$: after the last repeated prime or coincidence, adjoining a fresh prime adds a translate to the count and doubles the normalizer, so subadditivity of the cap makes the value nonincreasing. Use individual labels in a shell for this argument. The coupling transfers this convergence in probability. For every $`a\ge1`$ define

```math
\ell_{\ge a}=L_a-L_{a-1},\qquad \ell_a=\ell_{\ge a}-\ell_{\ge a+1}.
\qquad\text{(12)}
```

These are precisely the limits of the lengths, divided by $`\tau(A_D)`$, of the offset sets where $`n_D\ge a`$ and $`n_D=a`$, respectively. The assertion follows by finite differences **before** passing to the limit. Also $`\ell_{\ge a}\le w/a`$ and $`\sum_{a\ge1}\ell_a=L_1`$. For a fixed positive integer $`r`$ we may partition the offsets with hits into marks $`1,\ldots,r,>r`$ where the final mark collects $`n_D\ge r+1`$. Each mark set lies in $`[-\log A_D,w]`$ and is a union of $`O(\tau(A_D))`$ intervals since the count changes only at the endpoints of the original intervals. In particular on (10) all offsets are $`O_{C,w}((D+1)2^D)=o(2^J)`$.

## 5. Pivots at the top

Order the high labels by increasing depth, with sampling order at ties. Write $`\ell(t)`$ for the depth of label $`t`$ in this ordering; here $`\ell(t)`$ is a shell index, not a length from (12). Crucially, on (10),

```math
\sum_{t=1}^k 2^{\ell(t)-t}
\le \sum_{i>D}2^{J-i-(K_J-K_i)}
=\sum_{i>D}2^{S_i-s}\ll_{C,s}1.
\qquad\text{(13)}
```

Indeed sum the geometric series for the labels in each shell. The part from depths $`>L`$ has limit superior $`O_{C,s}((1+L)^{-3})`$ as $`J\to\infty`$, since then $`i>D\to\infty`$ as well. There are boundedly many labels at bounded depths by (10). For the infinite top law on $`G_C`$ the corresponding series is summable by exactly the same top-height bound. The top law has infinitely many labels, since its heights stay at most $`m`$.

Write $`\mathbf x`$ for the infinite top location sequence with laws (9). With independent fair bits $`\xi_t`$ define, for fixed $`\theta\in[1/4,1/2]`$,

```math
f_{\theta,h}(\mathbf x)=h^{-1}
  \Pr_\xi\left(\theta<\sum_t \xi_t x_t\le\theta+h\right).
```

We define $`f_\theta`$ as its limit in probability as $`h\downarrow0`$. The following argument proves existence and provides mixed moments on each restriction $`G_C`$.

Use $`a\ge1`$ independent rows of bits, i.e. independent columns uniform on $`\{0,1\}^a`$. Scan from the top, marking the first column increasing the rank at each stage. If the pivot indices in $`k`$ columns are $`t_1<\cdots<t_q`$ and the final rank is $`q\le a`$, the probability of this schedule is at most

```math
2^{-\sum_{j=1}^q(t_j-j)-(a-q)(k-q)}.
\qquad\text{(14)}
```

Indeed an $`h`$-dimensional linear subspace contains at most $`2^h`$ binary points by injective projection to $`h`$ coordinates. Each skipped column then costs at least one factor $`1/2`$ per later pivot and one per unit of rank still missing at the end. In the infinite model full rank is attained almost surely, and (14) with $`q=a`$ applies to the full pivot schedule.

For full rank the pivot columns form an integer matrix $`P`$ of determinant of absolute value at least one. Given nonpivots, the continuous density for the $`a`$ row sums at targets $`z_1,\ldots,z_a`$ is obtained by solving for the pivots at these targets and using the weight

```math
\frac1{|\det P|}
 \prod_{j=1}^a \frac{1_{\{x_{t_j}\text{ in its shell}\}}}{b x_{t_j}} .
\qquad\text{(15)}
```

Interpret the factor as zero outside the shell. This also applies to an integral with a bounded continuous test of finitely many locations by evaluating it at the solved configuration. In absolute value the density is bounded by $`(2/b)^a\prod_j2^{\ell(t_j)}`$. Thus integrating the pivot variables and averaging over schedules is justified by (13)–(14), with bounds depending on $`a,C,s`$.

For a product of $`a`$ functions $`f_{\theta,h_j}`$, integrate their row targets uniformly over the respective intervals. At the limiting common target $`\theta`$, the solved pivot locations almost surely avoid shell boundaries: given almost every column sequence, the nonpivot columns still span $`\mathbb R^a`$ (every pattern occurs infinitely often), so each solved coordinate varies nontrivially with at least one independent continuous nonpivot. Dominated convergence using (13)–(15) gives a common limit of these mixed moments for arbitrary shrinking widths. This works with the tests just described, including bounded factors depending on end counts and bottom data. Expanding an even power of $`f_{\theta,h}-f_{\theta,h'}`$ shows that the moments cancel in the limit, proving convergence in every finite $`L^p`$ on $`G_C`$. As $`C`$ increases these limits agree and define the claimed finite $`f_\theta`$ in probability. In particular (15), at common target $`\theta`$, integrated over nonpivots and averaged over columns, computes the mixed moment of $`f_\theta^a`$ with such tests. This proof requires no pointwise choice of a density simultaneously at all targets.

## 6. The conditional marked Poisson law

Consider any sequence $`\theta_J\to\theta`$ in the indicated range. For each of the finitely many mark sets $`I`$ in §4 count high subsets whose log sum minus $`X`$ lies in $`I`$. Write $`N_I`$ for this count and $`\ell_I`$ for the associated limit in (12), using $`\ell_{\ge r+1}`$ for the last mark. Under $`\mathcal B_J(m,s)`$, these counts converge jointly with the end environment to conditionally independent Poisson variables of means

```math
2^s R\,\ell_I f_\theta .
\qquad\text{(16)}
```

We give the proof, in particular handling dependencies between different high subsets.

First restrict to $`G_{J,C}`$, without renormalizing. Use a product of falling factorials of the mark counts, of total degree $`a\ge1`$, listing the required mark sets as $`I_1,\ldots,I_a`$ with repetitions. This counts ordered **distinct** high subsets, because the mark sets are disjoint. Sample $`a`$ independent uniform subset rows, multiply by $`2^{ka}`$, impose distinctness and require

```math
\sum_{t\le k} \xi_{jt} x_t\in\theta_J+2^{-J}I_j
\quad(1\le j\le a),\qquad x_t=2^{-J}\log p_t .
\qquad\text{(17)}
```

Here $`p_t`$ denotes the prime name of the high label in position $`t`$. The rows cannot be zero since the offsets are $`o(2^J)`$. We may include a bounded test $`g`$ of the end environment, continuous in finitely many top locations and depending also on finitely many end counts and bottom data. We can take the location test polynomial, by uniform approximation on compact cubes. The low divisor data and the mark sets are held fixed when integrating over high labels.

### 6.1. Bounds for all ranks

For a fixed bit matrix of rank $`q`$ take $`q`$ independent rows with a nonsingular minor on the pivot columns. For each such row the unscaled offset must be in one of at most $`\tau(A_D)`$ intervals of length $`w`$, ignoring the exact mark. Given the other labels, for fixed choices of these intervals the $`q`$ pivot logs are restricted to individual intervals of bounded length depending only on $`a,w`$, by the determinant bound and cofactors. By (2) and independence their probability is

```math
\ll_{a,w} \tau(A_D)^q\,2^{-Jq}\prod_{j=1}^q 2^{\ell(t_j)}
```

after the union bound. Combining with (14), the factor $`2^{ka}`$ and (11) gives a bound for each schedule of

```math
\ll_{a,w} (2^s R_D)^q\prod_{j=1}^q2^{\ell(t_j)-t_j}.
\qquad\text{(18)}
```

All constants here and below may include the test bound. This is summable on (10) by (13), uniformly, with a vanishing limit superior for schedules using any pivot at depth $`>L`$ as $`L\to\infty`$.

If $`q<a`$ and the final span contains exactly $`2^q`$ binary points, every remaining coordinate is a linear form of the $`q`$ projected binary coordinates taking values in $`\{0,1\}`$ on their **whole** cube. Such a form is zero or a copy of one coordinate, by testing unit vectors and their pairwise sums. A row is therefore zero or duplicated, excluded in (17). If the span is smaller in binary points, (14) for these schedules gains a further factor $`(1-2^{-a})^{k-t_q}`$ from the skipped columns after the last pivot, by conditioning there. Rank zero is already excluded. For bounded pivot depths $`t_q`$ is bounded by (10), whereas $`k=J+s-K_D\ge J+s-D-m\to\infty`$. Thus the contributions of all deficient ranks vanish. This is why the low multiplicities were grouped **before** distinctness of high subsets was imposed.

### 6.2. The full-rank limit

It suffices to handle bounded pivot depths. In their shells, replace the prime locations by continuous variables with densities (9), integrating one pivot at a time. The distribution-function discrepancy is $`\ll\exp(-c_L 2^{J/2})`$ by (2). With the other labels fixed, each row constraint in a pivot variable is constant or an interval union with $`O(\tau(A_D))`$ endpoints. The product with a fixed polynomial location test thus has variation $`O_{g,a}(1+\tau(A_D))`$ there. Integration by parts shows that the total error is negligible even multiplied by $`2^{ka}`$, since $`k\le J+m`$ and $`\tau(A_D)\le\tau(B)2^{D+m}`$. There is no need to impose distinct prime names in these integrals because we are studying the surrogate counts from §4.

Integrate the continuous pivots using (15). In the target coordinates this yields the factor

```math
2^{ka-Ja}\prod_{j=1}^a |I_j|
= (2^s R_D)^a\prod_{j=1}^a \frac{|I_j|}{\tau(A_D)},
```

with the remaining integrand averaged over the target sets in (17); zero length gives zero contribution. By §4 the factor converges in probability to $`(2^sR)^a\prod_j\ell_{I_j}`$. Every target in this average tends uniformly to $`\theta`$, regardless of the mark shapes. Using common bit columns for the finite and infinite sequences, the nonpivot sums converge in probability by the $`\ell^1`$ coupling. At the limiting solution the pivot locations avoid boundaries almost surely by §5. Thus the bounded-depth integrals converge to those of (15) with common target $`\theta`$ and the limiting test, multiplied by the indicated factor. All factors are bounded for fixed $`C,L,m,s,a,w`$. The end-indicator convergence in §4 and (18) permit first taking the limit and then sending $`L\to\infty`$.

Writing $`\mathbb E_{m,s}^{\infty}`$ for expectation under the end law, we have consequently proved

```math
\mathbb E\!\left[1_{G_{J,C}}g\prod_I (N_I)_{a_I}\mid\mathcal B_J(m,s)\right]
\ \longrightarrow\
\mathbb E_{m,s}^{\infty}\!\left[1_{G_C}g\prod_I(2^sR\ell_I f_\theta)^{a_I}\right].
\qquad\text{(19)}
```

Here $`(N)_h`$ denotes the falling factorial and $`a_I`$ records the multiplicity in the list. Degree zero follows directly from the coupling. Fixed bottom-prefix tests are eventually independent of the sampled high labels conditional on the counts and bottom data used in (17); top locations can be indexed within each depth and padded by zeros if needed.

### 6.3. Identification

On each restriction the joint laws of the end data and the finitely many mark counts are tight: use convergence of the environment and the bounded first moments. The environment is a countable collection of count, prime and location coordinates with their usual discrete or real topologies. Along any convergent subsequence the mixed factorial moments pass to the limit by (19) at higher degrees and uniform integrability. Continuous cylinder tests determine the finite measures on the environment. Thus, conditionally on it, the limiting mark counts have all joint factorial moments of independent Poisson variables with the means in (16). These means are finite almost surely. The conditional moments identify the joint law: expand the generating function at one with nonnegative increments by monotone convergence to obtain the finite Poisson exponential. This conditional argument avoids requiring moment determinacy of the mixing law.

This proves (16) on each restriction. Remove (10) using §4; bounded tests can also be multiplied by $`W_J`$ using (8) and the finite-prefix approximation of the weight. The total divisor count is the sum of the marks with their multiplicities, using the last mark $`>r`$ simply as a flag when testing equality to $`r`$. Thus (16) gives convergence for both positivity and each exact count, since these are events in discrete count coordinates. The surrogate and genuine counts agree with probability tending to one as observed in §4; (8) likewise handles this replacement with the weight included.

## 7. The phase functions

Under the limiting end law with parameters $`(m,s)`$ and conditional on the environment, let $`P_a`$ for $`a\ge1`$ be independent Poisson variables of means $`2^sR\ell_a f_\theta`$. By (12) only finitely many of them are nonzero almost surely. Let $`\pi_\alpha`$ be the conditional probability that $`\sum_{a\ge1} aP_a`$ satisfies the chosen count condition. This agrees with the finite list including the last flag in (16), by addition of Poisson variables. Define

```math
G_\alpha(m,s;\theta)
=\kappa(m-s,m)\mathbb E_{m,s}^{\infty}[W_\infty\,\pi_\alpha],
```

with value zero for $`m<0`$ or $`s>m`$. By (4) and (16), whenever $`\theta_J\to\theta`$,

```math
J^{3/2}\mathbb E[W_J1_{E_\alpha};\mathcal B_J(m,s)]
\longrightarrow G_\alpha(m,s;\theta).
\qquad\text{(20)}
```

This statement holds for every convergent sequence of phases, not just for a single fixed phase. In particular each $`G_\alpha(m,s;\cdot)`$ is continuous: if $`\theta_n\to\theta`$, use successively larger $`J_n`$ with $`\theta_{J_n}=\theta_n`$ to approximate the limiting values at $`\theta_n`$ to within $`1/n`$ by (20) for fixed $`\theta_n`$, and apply (20) to this new sequence. Here $`y=\exp(2^{J_n}\theta_n)`$ can be real.

Take the difference between two consecutive ceilings and sum:

```math
\Phi_\alpha(\theta)
=\sum_{m\ge0}\sum_{s\le m} b^s
\big[G_\alpha(m,s;\theta)-G_\alpha(m-1,s;\theta)\big].
\qquad\text{(21)}
```

The bracket is nonnegative by (20) and the series converges uniformly by (6). Equations (3), (6) and (20) give, along every sequence with $`\theta_J\to\theta`$,

```math
2^{\eta J}J^{3/2}\varepsilon_\alpha(y,w)\longrightarrow \Phi_\alpha(\theta).
```

By continuity and compactness the asymptotic with $`\Phi_\alpha(\theta_J)`$ on the right has uniform $`o(1)`$ error for $`\theta_J\in[1/4,1/2]`$. At a common endpoint $`X=2^{J-1}`$ both $`J`$ and $`J+1`$ are admissible, giving $`\Phi_\alpha(1/4)=2^\eta\Phi_\alpha(1/2)`$. Consequently

```math
F_\alpha(t)=b^{3/2}\theta^\eta\Phi_\alpha(\theta),
\qquad \theta=2^{t-\lfloor t\rfloor-2},
\qquad\text{(22)}
```

is continuous and one-periodic. Since $`\log X=Jb+O(1)`$, (22) yields (1). Ford's Corollaries 2 and 7 cited above give strict positivity everywhere by taking $`y`$ to infinity at each phase.

Finally $`G_+=\sum_{r\ge1}G_r`$ at each fixed $`(m,s,\theta)`$ because the compound Poisson sum is finite almost surely. This identity survives the finite differences in (21) and then the summation, by nonnegativity of the differences. Thus $`F_+=\sum_r F_r`$. The convergence is uniform by monotonicity of the partial sums and continuity on the compact phase circle. Truncating the vector at a fixed large $`r`$, using (1) on the finite part and the total mass, proves the asserted total variation convergence. Each phase occurs along a sequence tending to infinity; restricting $`y`$ to integers also permits such sequences by rounding, with (1) applied to the resulting phases. Changing the inclusion of an interval endpoint costs at most the density of multiples of one integer of size $`\gg y`$ per endpoint, negligible here.
