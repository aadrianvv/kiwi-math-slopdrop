# Tenenbaum’s discrepancy exponent for all positive powers of the logarithm

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r232.md)

## The question and the answer

Let $`\tau(n)`$ count positive divisors, and put

```math
F(s)=s^\alpha\quad (s\ge0),\qquad
\Delta(n)=\sup_{0\le u\le v\le1}
\left|\#\{d\mid n:\ u<\{F(\log d)\}\le v\}-(v-u)\tau(n)\right|.
```

As in G. Tenenbaum, [*Uniform distribution on divisors and Behrend sequences*, L'Enseignement Mathématique 42 (1996), 153–197, author PDF p. 13, conjecture after (2.19)](https://tenenb.perso.math.cnrs.fr/PPP/Udd%2BBehrend.pdf#page=13), let $`\ell(\alpha)`$ be the infimum of real $`\xi`$ such that $`\Delta(n)<\tau(n)^\xi`$ on a sequence of logarithmic density one. The conjectured value is $`\max\{0,1-\alpha/(1-\log 2)\}`$, with the case $`\alpha=1`$ singled out for attention.

**Theorem.** For each fixed $`\alpha>0`$,

```math
\boxed{\displaystyle
\ell(\alpha)=
\begin{cases}
1-\alpha/2,&0<\alpha<1,\\
\log(4/\pi)/\log 2,&\alpha=1,\\
1/2,&\alpha>1.
\end{cases}}
```

This contradicts the proposed formula at every positive $`\alpha`$. At $`\alpha\ne1`$ the result concerns this infimum: every strictly larger exponent works on a set of logarithmic density one, while for every strictly smaller exponent the reverse strict inequality holds on a set of **positive lower logarithmic density**. No density-one lower bound for those powers or membership of the endpoint in the defining set is asserted. At $`\alpha=1`$ the exponent holds in natural density, with a Gaussian fluctuation theorem, even after multiplying the logarithm by any fixed nonzero real number.

## Prior work and what is new

**Earlier bounds.** The [Hall–Tenenbaum estimate (2.15)](https://tenenb.perso.math.cnrs.fr/PPP/Udd%2BBehrend.pdf#page=12) already gives upper exponent $`1/2`$ above one, and $`1+\log(1-\alpha/2)/\log 4`$ below one. Tenenbaum's (2.19) gives a lower bound for small $`\alpha`$. For the linear case, [Corollary 11, (5.7)](https://tenenb.perso.math.cnrs.fr/PPP/Udd%2BBehrend.pdf#page=30) credits R. R. Hall and I. Kátai independently for the upper exponent $`\log(4/\pi)/\log 2`$. Our lower bounds establish sharpness in the linear and superlinear cases. For $`0<\alpha<1`$ the new upper exponent strictly improves (2.15), by strict concavity of $`\log(1-\alpha/2)+\alpha\log 2`$ between its two zeros at $`0,1`$, and we obtain the matching lower bound in the infimum sense.

**Related model.** In a different setting, L. Borges Fernandes [§3, Theorem 2 and the discussion before Conjecture 2](https://zenodo.org/records/24559951) proved the same exponent for the **expectation** of $`K W_1`$ for the $`K=2^r`$ subset sums of $`r`$ independent uniform circle phases, with $`W_1`$ measuring the distance of their empirical law to Haar measure. His Theorem 6 concerns arithmetic means of transport distances, not typical discrepancy. He identified the rate $`\log\pi-1`$ and proposed a second-moment route for typical behavior, leaving the correlations and logarithmic singularities unresolved. Part I controls these issues for arithmetic discrepancy by selecting separated integer frequencies and weighting a discretized Fourier product. It does not use an expectation bound to infer a typical lower bound.

Section and equation numbers are local to each part. All logarithms are natural.

## Part I. The linear case in natural density

### 1. Statement

Let $`\tau(n)`$ and $`\omega(n)`$ denote the number of positive divisors and of distinct prime factors. For fixed $`\lambda\ne0`$ put

```math
\Delta_\lambda(n)=\sup_{0\le u\le v\le1}
 \left|\#\{d\mid n:\ u<\{\lambda\log d\}\le v\}-(v-u)\tau(n)\right|.
```

**Theorem.** For every fixed real $`\lambda\ne0`$, with $`n`$ uniform on $`[1,N]\cap\mathbb N`$, $`X=\log N`$, $`t=\log X`$ and $`a=\log(4/\pi)`$, we have

```math
\Pr\!\left(\left|\log\Delta_\lambda(n)-a\,\omega(n)\right|
 \le C_\lambda\log t\right)\longrightarrow1.
\qquad\text{(1)}
```

In particular in natural density, hence also logarithmic density,

```math
\Delta_\lambda(n)=\tau(n)^{\log(4/\pi)/\log 2+o(1)}.
```

Thus the conjecture is false, and at $`\alpha=1`$ the existing upper exponent is exact:

```math
\boxed{\ell(1)=\log(4/\pi)/\log 2=0.34850\ldots .}
```

By Erdős–Kac, (1) also gives

```math
\frac{\log\Delta_\lambda(n)-at}{a\sqrt t}\ \xrightarrow{d}\ \mathcal N(0,1).
```

Here we have used $`\log\tau(n)=(\log2)\omega(n)+O_{\mathbb P}(1)`$, since the expected count of repeated prime factors is bounded by $`\sum_p\sum_{j\ge2}p^{-j}`$.

The lower bound is the main point. A first-moment estimate at a fixed frequency does not yield a typical lower bound. We use many frequencies and look in a short window under a change of measure weighted by the Fourier magnitude.

### 2. Fourier reduction

Write $`e(x)=\exp(2\pi i x)`$ and set

```math
S_h=\sum_{d\mid n}e(h\lambda\log d)
=\prod_{p^v\parallel n}\sum_{j=0}^v e(jh\lambda\log p).
```

For all integers $`h,H\ge1`$,

```math
\frac{|S_h|}{2\pi h}\le\Delta_\lambda(n)
 \ll \frac{\tau(n)}H+\sum_{j=1}^H \frac{|S_j|}{j}.
\qquad\text{(2)}
```

For the left inequality integrate by parts using the signed measure of the points minus $`\tau(n)`$ times Haar measure and the primitive given by its mass on $`(x,1]`$. This includes any atom at zero via total mass zero (equivalently use $`e(hy)-1=\int_0^y 2\pi ih\,e(hx)\,dx`$). The right inequality is Erdős–Turán on circular intervals, allowing arbitrary endpoint conventions by limits.

Put

```math
M=4/\pi,\qquad g(x)=\frac{2|\cos(\pi x)|}{M}.
```

For a prime occurring once the local magnitude is $`M g(h\lambda\log p)`$, and $`\int_0^1g=1`$. The mean of $`\log g`$ under the probability density $`g`$ is

```math
I=\int_0^1g\log g=\log\pi-1>0 .
\qquad\text{(3)}
```

Indeed substitution $`u=\sin(\pi x)`$ on $`[0,1/2]`$ gives $`\log(\pi/2)+\tfrac12\int_0^1\log(1-u^2)\,du`$. The variance under that density is strictly positive and the absolute third moment finite.

We use Mertens' estimates and the classical prime number theorem with error $`O(y\exp(-c\sqrt{\log y}))`$. For any specified prime range up to $`N`$ the count of prime divisors of $`n`$ has mean equal to its reciprocal prime sum up to $`O(\pi(N)/N)`$ and variance at most that sum plus $`O(1)`$, by $`\Pr(pq\mid n)\le1/(pq)`$ for distinct primes.

### 3. Upper bound in natural density

Take $`Y=\exp(t^4)`$, $`R=\exp(X/t^4)`$ and let $`k`$ count primes dividing $`n`$ in $`(Y,R]`$. With probability tending to one, all these primes occur once, $`k\le2t`$, and the other prime powers together contribute at most $`C\log t`$ factors with multiplicity. Indeed their distinct-prime mean is $`8\log t+O(1)`$, so use the variance bound and the bounded expectation for repeats. Thus

```math
|S_h|\le t^C M^{\omega(n)}
\prod_{\substack{Y<p\le R\\p\mid n}}g(h\lambda\log p)
\qquad\text{(4)}
```

on this event, increasing the absolute $`C`$ if needed.

The indicated prime set can be replaced in probability estimates at total variation cost $`o(1)`$ by independent Poisson counts of means $`1/p`$. For a direct proof compare first with independent Bernoulli variables of means $`1/p`$. Write $`L=\sum_{Y<p\le R}1/p\sim t`$. Both laws give $`o(1)`$ probability of count above $`10t`$ by the factorial-moment bound $`L^l/l!`$ at $`l=\lceil10t\rceil`$. For any prescribed set of $`l\le10t`$ primes expand the exclusions of remaining primes by Bonferroni through $`J=2\lceil50t\rceil`$ terms of positive degrees. Summed over such sets of size $`l`$, the remainders of the two laws total at most $`2L^{l+J+1}/(l!(J+1)!)`$. The differing floor terms cost at most $`\sum_{j=0}^J R^{l+j}/N`$. Both errors summed over $`l`$ are $`o(1)`$. The Poisson replacement costs $`O(\sum_{p>Y}p^{-2})`$.

Conditional on total $`k`$, use independent prime labels of probabilities $`1/(pL)`$. Uniformly for $`1\le h\le X^2`$,

```math
\frac1L\sum_{Y<p\le R}\frac{g(h\lambda\log p)}p=1+O_\lambda(t^{-3}).
\qquad\text{(5)}
```

Indeed partial summation and the Lipschitz property replace the numerator by $`\int_{\log Y}^{\log R} g(h\lambda u)\,du/u`$ with error
$`\ll_\lambda (1+X^2)\int_{t^4}^\infty e^{-c\sqrt u}\,du+O(e^{-ct^2})`$.
The integral differs from $`\int_{\log Y}^{\log R}du/u`$ by $`O_\lambda(1/(h t^4))`$ since $`g-1`$ has a bounded periodic primitive. The constant function gives the analogous estimate for $`L`$.

By (5) the expected product in (4) in this model is bounded uniformly for $`k\le2t`$. The harmonic sum of these products through $`\lfloor X^2\rfloor`$ is at most $`t^3`$ with probability tending to one by Markov, since its conditional expectation is $`O(t)`$. Transfer back, ignoring the negligible repeated-label probability. With $`H=\lfloor X^2\rfloor`$, the first term on the right of (2) is $`o(1)`$ with high probability by the factor counts above. This proves the upper half of (1).

### 4. Lower bound: localizing the prime factors

Now take **all** prime factors above $`Y`$. With probability tending to one,

```math
n=c\prod_{i=1}^k p_i,\qquad
p_i>Y\text{ distinct},\qquad
t/2\le k\le2t,\qquad
\Omega(c)\le20\log t,
\qquad\text{(6)}
```

where $`c`$ consists of the prime powers up to the prime cutoff $`Y`$ and $`\Omega`$ counts factors with multiplicity. This follows from the same estimates, since $`\log\log Y=4\log t`$.

Partition $`(Y,N]`$ into boxes of relative interval lengths between $`t^{-4}`$ and $`3t^{-4}`$ (merge any short last piece). We can condition on $`c,k`$ and the ordered prime boxes, keeping only boxes whose upper endpoints have product at most $`N/c`$, and work with independent uniform primes in the boxes. To see this rigorously, give each ordered box vector weight $`\prod_i |B_i|/(N k!)`$ where $`|B_i|`$ counts primes in its box, and then sample the labels independently. Distinct labels give exactly the correct mass on admissible integers upon summing the orderings. The missed boundary requires $`n\ge N/(1+3t^{-4})^{2t}`$ and so costs $`o(1)`$. Repeated labels have total mass at most the probability of some $`p^2\mid n`$, $`p>Y`$, because each integer gets mass at most $`1/N`$ even counting all orderings with repeats. Thus it suffices to prove a uniform conditional high-probability assertion, ignoring repeats on transfer back.

For a uniform prime $`p`$ in any such box, uniformly for integers $`t^{100}\le |m|\le X^2`$,

```math
|\mathbb E e(m\lambda\log p)|\ll_\lambda t^{-96}.
\qquad\text{(7)}
```

In fact the prime number theorem and partial summation on a box starting at $`P`$ replace this mean by the normalized $`du/\log u`$ integral, at error
$`\ll_\lambda (1+|m|)t^4(\log P)\exp(-c\sqrt{\log P})`$,
smaller than any negative power of $`t`$. Integration by parts against $`u^{2\pi i m\lambda}`$ bounds the normalized integral by $`O_\lambda(t^4/|m|)`$.

### 5. Many usable frequencies

Keep $`c,k`$ and the boxes fixed as in §4. Let

```math
H=\lfloor e^{Ik} t^{500}\rfloor .
```

For large $`N`$, $`2t^{50}H\le X^2`$ since $`2I<2`$. There is a set $`\mathcal H`$ of at least $`H t^{-300}`$ integers $`1\le h\le H`$ with the following properties:
* Every local sum for $`p^v\parallel c`$ at frequency $`h`$ has magnitude at least one.
* Each $`h\ge t^{100}`$, and for distinct $`h,h'\in\mathcal H`$,

```math
|u h+v h'|\ge t^{100}\quad
(0<\max(|u|,|v|)\le t^{50},\ u,v\in\mathbb Z).
\qquad\text{(8)}
```

Indeed, consider the vectors $`(\{j\lambda\log p\})_{p\mid c}`$ for $`0\le j\le H`$, partitioning coordinate $`p^v\parallel c`$ into $`20(v+1)`$ equal intervals. There are at most $`40^{\Omega(c)}\le t^{74}`$ cells. Subtract the smallest index in the most populated cell from all the others there. For each resulting positive difference $`h`$ we have $`\|h\lambda\log p\|\le1/(20(v+1))`$, so the real part of the local sum is at least $`(v+1)\cos(\pi/10)>1`$. Remove $`h<t^{100}`$. For each remaining $`h`$, the number of potential partners violating (8) is $`O(t^{200})`$: for each of $`O(t^{100})`$ coefficient pairs with $`v\ne0`$ there are $`O(t^{100})`$ integers $`h'`$ in the forbidden interval, and $`v=0`$ cannot violate it. Greedy selection gives the claim. This construction does not use the within-box labels.

Partition the circle into $`m_0=\lceil t^6\rceil`$ equal bins. For $`h\in\mathcal H`$ and any one label $`p_i`$ the bin probabilities of $`\{h\lambda\log p_i\}`$ agree with uniform bin probabilities up to a relative error $`O_\lambda(t^{-35})`$. For $`h\ne h'`$ in the set, the same holds on bin pairs relative to **independent** uniform bins. Indeed apply the one- and two-dimensional Erdős–Turán–Koksma inequalities with cutoff $`\lfloor t^{50}\rfloor`$. By (7)–(8) the absolute interval or rectangle error is

```math
\ll_\lambda t^{-50}+(\log t)^2 t^{-96},
```

whereas a uniform bin pair has mass $`m_0^{-2}`$. Across $`k\le2t`$ independent labels, the relative errors remain $`o(1)`$ uniformly in all bin arrays. In particular they apply to expectations of any nonnegative functions of those bins, even on very rare events. We will use only the one- and two-frequency comparisons.

### 6. The tilted window

Let $`g_*`$ be the infimum of $`g`$ on each bin, made constant there. Then $`0\le g_*\le g`$, $`\|g-g_*\|_\infty\ll t^{-6}`$ and $`m_*=\int_0^1g_*=1+O(t^{-6})`$. For independent uniform points $`U_1,\ldots,U_k`$ set

```math
W=\prod_{i=1}^k g_*(U_i),\qquad
F=W\,1_{\{e^{Ik}\le W\le t e^{Ik}\}} .
```

We claim uniformly that

```math
\mathbb E F\gg (\log t)/\sqrt{k}.
\qquad\text{(9)}
```

Indeed, weighting each point by the density $`g_*/m_*`$ gives

```math
\mathbb E F=m_*^k\Pr_*\left(Ik\le\sum_{i=1}^k\log g_*(U_i)\le Ik+\log t\right).
```

The zero bins have no tilted mass. The tilted mean of $`\log g_*`$ is $`I+O(t^{-3})`$ since $`x\log x`$, extended by zero, is Hölder of exponent $`1/2`$ on $`[0,2]`$. Its variance tends to the positive variance in (3) and its absolute third moment stays bounded by continuity of $`x|\log x|^j`$ at zero for $`j=2,3`$. Hence Berry–Esseen gives the claimed lower bound: the corresponding normal interval has probability $`\gg(\log t)/\sqrt{k}`$ and the approximation error is $`O(1/\sqrt k)`$.

For each $`h\in\mathcal H`$ let $`F_h`$ be the same function of the points $`\{h\lambda\log p_i\}`$. Write $`m_F=\mathbb E F`$ in the independent uniform model. The relative comparisons of §5 imply, uniformly in our conditional model,

```math
\mathbb E F_h=(1+o(1))m_F,\qquad
\mathbb E F_hF_{h'}=(1+o(1))m_F^2\quad(h\ne h').
```

Also $`F_h^2\le t e^{Ik}F_h`$. Thus the relative variance of $`\sum_{h\in\mathcal H} F_h`$ is at most

```math
o(1)+O\left(\frac{t e^{Ik}}{|\mathcal H|\,m_F}\right)=o(1)
```

by (9) and the chosen size of $`H`$. With probability tending to one some $`F_h>0`$, so at this frequency

```math
\prod_{i=1}^k g(h\lambda\log p_i)\ge e^{Ik}.
```

The small-prime factors have all been protected. From (2), on distinct labels,

```math
\Delta_\lambda(n)\ge\frac{M^k e^{Ik}}{2\pi H}
\gg M^{\omega(n)}t^{-C}
```

for an absolute $`C`$, using $`\omega(n)-k\le20\log t`$. The estimate transfers by §4. This proves the lower half of (1), and completes the proof.

For the density interpretation, the estimates with $`t=\log\log N`$ can equivalently use $`\log\log n`$ after discarding $`n<\sqrt N`$. For the $`o(1)`$ exponent on a single density-one sequence one may discard the exceptions to $`|\omega(n)-\log\log n|\le(\log\log n)^{2/3}`$ and $`\Omega(n)-\omega(n)\le\log\log\log n`$; these exceptions have density zero by the variance and bounded-mean estimates above. Natural density one implies logarithmic density one by partial summation.

## Part II. Every nonlinear power in logarithmic density

### 1. The two probability bounds

Use $`F,\Delta`$ from the opening statement. Below assume $`\alpha\ne1`$. Write

```math
X=\log N,\quad t=\log X,\quad q=\min(\alpha,1),\quad
b=\log 2,\quad \rho=1-q/2 .
```

We prove, with $`n\le N`$ sampled with weights proportional to $`1/n`$, for each $`\epsilon>0`$,

```math
\Pr(\Delta(n)\ge\tau(n)^{\rho+\epsilon})\to0,\qquad
\liminf_{N\to\infty}\Pr(\Delta(n)>\tau(n)^{\rho-\epsilon})>0.
\qquad\text{(1)}
```

These are exactly sufficient to determine the infimum. The second assertion does not claim a density-one lower bound.

The main mechanism is as follows. At $`\alpha<1`$, the scale $`\log p\asymp X^{1-\alpha}`$ separates the primes which can be made coherent from those producing oscillation. For $`\alpha>1`$ we can use almost all the prime factors as oscillating labels. In a fourth moment the surviving labels have a constrained incidence pattern among the four divisors. The two crossed pair types bring a mixed oscillation gain which just needs the strict inequalities $`\log(3/2)<1/2<\log 2`$.

### 2. Sampling and smooth scales

Take independent geometric valuations with $`\Pr(V_p\ge a)=p^{-a}`$ for primes $`p\le N`$ and nonnegative integers $`a`$. The law of their product $`n=\prod p^{V_p}`$ conditional on $`n\le N`$ is the desired logarithmic sampling. The conditioning probability is

```math
\prod_{p\le N}(1-1/p)\sum_{n\le N}1/n\ \longrightarrow e^{-\gamma_{\rm E}}>0
```

by Mertens' product theorem. We work **before** this conditioning: for the upper bound we may discard any samples already known to have $`n>N`$, whereas for the lower bound we ensure $`n\le N`$ on the event used.

Let

```math
L=\begin{cases} X^{1-\alpha},&0<\alpha<1,\\ t^4,&\alpha>1.\end{cases}
```

Constants $`A\ge1`$ and $`H\ge3`$ will be fixed. Put

```math
m=\lfloor\log(X/(AL))\rfloor-H,\qquad P_j=AL e^j\quad (1\le j\le m)
```

with $`H`$ integral. Thus $`m=qt+O(\log t)`$ and
$`e^{-H-1}X<P_m\le e^{-H}X`$. Choose a smooth nonnegative $`\psi`$ supported on $`[-1,1]`$ whose integer translates sum to one, for instance by normalizing a smooth bump positive on $`(-1,1)`$ by its sum of translates. In particular $`\int\psi=1`$.

Fix a further constant $`0<\delta<1`$. Above $`y=\exp(\delta L)`$ replace the geometric counts by independent Poisson counts of means $`1/p`$ at total variation cost $`O(\sum_{p>y}p^{-2})=o(1)`$. Split each count independently into scales $`j`$ with probabilities $`\psi(\log(\log p/P_j))`$ and a residual category with the remaining probability. The supports lie above $`y`$ and below $`N`$. Thus each scale count $`k_j`$ is independent Poisson of mean

```math
\sum_p p^{-1}\psi(\log(\log p/P_j))=1+O(\exp(-c\sqrt{P_j})).
\qquad\text{(2)}
```

Conditionally on the counts, the scale labels are independent primes with probabilities proportional to these summands. Let $`c_0`$ be the **core integer**, the product of the prime powers up to $`y`$ and of all residual labels, independent of the scale samples. Denote by $`K=\sum k_j`$ the number of scale labels. With probability $`1-o(1)`$ no prime above $`y`$ occurs twice. On this event

```math
n=c_0\prod_{i=1}^K p_i,\qquad \tau(n)=\tau(c_0)2^K,\qquad
\log d=\log a+\sum_{i\in S}x_i,\quad x_i=\log p_i,
```

uniquely for each divisor, with $`a\mid c_0`$ and $`S\subseteq[K]`$. In moment estimates use this labeled description formally even on repeats; transfer only probabilities after removing repeats.

Uniformly for the counts and cores used below, one can replace each log label $`x_i`$ from scale $`j`$ in conditional Fourier moments by the continuous law

```math
\psi(\log(x/P_j))\,dx/x .
\qquad\text{(3)}
```

Here is the precise justification. The classical prime number theorem with error $`O(u e^{-c\sqrt{\log u}})`$ and partial summation give (2) and replace the expectation of a test function on $`[P_j/e,eP_j]`$ by (3) with error $`\ll (1+\|f\|_\infty+\|f'\|_\infty)P_j^2 e^{-c'\sqrt{P_j}}`$, decreasing $`c'>0`$ if needed. We use phases with at most four signed terms $`hF(\log a+\sum_{i\in S}x_i)`$, $`1\le h\le X^2`$, and the exponential $`e(u)=\exp(2\pi i u)`$. The core has $`\log c_0\le X`$, there are $`O(t)`$ labels, and the derivatives of these exponentials in any active variable have size $`X^{O_\alpha(1)}`$: their arguments of $`F`$ are at least $`P_j/e`$ in the terms depending on it. Terms not depending on that variable are constant, including possible $`F(0)`$. Since $`P_j\ge L\ge t^4`$ eventually, the error is smaller than any fixed power of $`X^{-1}`$, even after replacing all variables one at a time. All moments summed below have at most $`X^{O(1)}`$ terms, as we restrict to cores with $`\tau(c_0)\le X^2`$ and $`K\le2t`$. Thus negligible errors in Fourier moments can be suppressed. This replacement is not a total variation assertion about the labels.

### 3. Profiles

Fix $`\eta=1/10`$. For $`K_j=\sum_{l\le j} k_l`$, $`K_0=0`$, impose

```math
\begin{split}
|K_j-j|&\le\eta j+C_0,\\
|K-K_j-(m-j)|&\le\eta(m-j)+C_0\qquad(0\le j\le m).
\end{split}
\qquad\text{(4)}
```

For any desired failure probability these hold with at least the complementary probability, for a sufficiently large constant $`C_0`$. Indeed (2) has total error $`o(1)`$, and Poisson exponential bounds give $`O_\eta(e^{-c_\eta(l+C_0)})`$ for a violation at length $`l`$ from either end, summable in $`l`$. We can also require $`|K-m|\le t^{2/3}`$ at cost $`o(1)`$. All labels subject to (4) have

```math
\sum_i x_i\ll_{C_0} P_m
```

by summing the upper suffix bound against a geometric series. Choose $`H`$ sufficiently large depending on $`C_0`$ that the sum is at most $`X/2`$. Some label has $`x_i\ge c_1 X`$, with a fixed $`c_1>0`$ depending only on $`H,C_0`$: take a suffix of fixed length larger than $`(C_0+1)/(1-\eta)`$. In particular $`c_1`$ need not depend on $`A`$.

For the upper bound take $`A=1`$ and $`\delta=1/2`$. We may restrict to $`\log c_0\le X`$. With probability $`1-o(1)`$ under the unconditioned sampling,

```math
\log\tau(c_0)=b(1-q)t+o(t).
\qquad\text{(5)}
```

Indeed primes below $`y`$ have reciprocal sum $`(1-q)t+O(\log t)`$, the distinct count there has variance $`O(t)`$, and repeated factors have bounded expected number. Above $`y`$ the residual Poisson mass is $`O(1)`$ since the full reciprocal sum there is $`m+O(1)`$ and (2) applies. For definiteness the fluctuation tolerance in (5) can be $`O(t^{2/3})`$.

For the lower bound fix $`C_0`$ so the profile event has probability at least $`3/4`$ eventually, and choose $`H`$ as above. Require that **no** residual labels occur above $`y`$. This costs only a constant factor in probability for fixed $`A,\delta,H`$, independently of both the core below $`y`$ and the scale labels. We impose extra core conditions in §§5–6. In all cases (5) then holds with probability tending to one for the small-prime core, and $`\log c_0\le X/2`$ on the lower event, ensuring $`n\le N`$.

### 4. Oscillation and second moments

Condition on the core and profile. Use (3) throughout the moment computations. For any mask $`S`$ and core divisor $`a`$, write

```math
s(a,S)=\log a+\sum_{i\in S} x_i,\qquad
T_h=\sum_{a\mid c_0}\sum_{S\subseteq[K]}e(hF(s(a,S))).
```

All arguments $`s`$ are bounded by $`2X`$.

We record an integration-by-parts observation. Suppose the phase is a signed sum of at most four functions $`F(s)`$, and along a coordinate direction or the difference of two coordinate directions all nonzero signed derivatives have the same sign. Take $`P`$ to be the smaller relevant label scale (the sole scale in the one-coordinate case). If the modulus of the phase derivative is at least $`D>0`$, the integral is $`O_{r,\alpha}((PD)^{-r})`$ for every fixed positive integer $`r`$. Indeed along this direction every changing $`s`$ is at least $`P/e`$, with slope $`\pm1`$. The derivatives of order $`l+1`$ of the phase have modulus at most $`O_{l,\alpha}(P^{-l})`$ times the modulus of the first derivative. The smooth compactly supported amplitude from (3) has directional derivatives of order $`l`$ bounded in $`L^1`$ by $`O_l(P^{-l})`$. Repeated integration by parts with the reciprocal phase derivative gives the estimate. It holds as well if the first derivative dominates a positive constant times the sum of the absolute individual derivatives, with constants also depending on that fraction.

In $`|T_h|^2`$, for different masks take a coordinate of largest scale $`j`$ in the symmetric difference. Here $`D\gg_\alpha 1/L`$ for $`\alpha<1`$, while $`D\gg_\alpha 1`$ for $`\alpha>1`$, uniformly in $`h\ge1`$. The number of ordered mask pairs with this largest differing scale is at most $`2^K2^{K_j}`$. Hence by (4) all off-mask terms together have total absolute integral bounded by

```math
\ll_{r,\alpha,C_0} 2^K\tau(c_0)^2
\begin{cases}
 A^{-r},&\alpha<1,\\
 (AL)^{-r},&\alpha>1,
\end{cases}
\qquad\text{(6)}
```

for $`r\ge2`$, using $`\sum_{j\ge1}2^{(1+\eta)j} e^{-rj}<\infty`$. Same-mask terms trivially cost at most $`2^K\tau(c_0)^2`$.

Erdős–Turán now gives the upper bound in (1). Indeed apply

```math
\Delta(n)\ll \frac{\tau(n)}{\lfloor X^2\rfloor}
+\sum_{1\le h\le X^2}\frac{|T_h|}h
```

on distinct labels, with the endpoint convention justified by taking limits. In the formal label model the conditional expected sum is $`\ll_{\alpha,C_0}t\,2^{K/2}\tau(c_0)`$ by (6) and Cauchy–Schwarz. With probability tending to one it is at most $`t^3 2^{K/2}\tau(c_0)`$. By (5) and $`K=qt+o(t)`$ this is $`\exp(b\rho t+o(t))`$, whereas $`\tau(n)=\exp(bt+o(t))`$. The profile failure probability can be made arbitrarily small, and conditioning on $`n\le N`$ costs a bounded factor. This proves the first half of (1).

### 5. Lower-bound second moments

We now use $`h=1`$ and the lower events from §3. Write $`T=T_1`$.

**Case $`0<\alpha<1`$.** Impose $`\log c_0\le c_2 L`$ for sufficiently small fixed $`c_2>0`$. The constant can be chosen so that for all masks containing a fixed label $`x_i\ge c_1X`$,

```math
0\le F(s(a,S))-F(s(1,S))
\le \alpha(c_1X)^{\alpha-1}c_2 L\le1/10.
```

This core condition costs at most, say, half the probability below $`y`$ by taking $`\delta`$ sufficiently small, since the expected log of that core is $`O(\delta L)`$ by Mertens' estimates. The same-mask part of the second moment is the integral of a sum of squared moduli over masks; the indicated half of the masks contribute at least $`2^{K-3}\tau(c_0)^2`$. Take $`A`$ sufficiently large that (6) costs at most half that lower bound. The constants in (6) are independent of $`A`$. Thus

```math
\mathbb E |T|^2\gg 2^K\tau(c_0)^2 .
\qquad\text{(7)}
```

**Case $`\alpha>1`$.** Use $`A=1`$, $`\delta=1/2`$. Set $`\beta=\max(2-\alpha,0)<1`$ and fix $`0<\zeta<(1-\beta)/4`$. We may impose

```math
\log c_0\le t^5,\qquad \tau(c_0)\le t^{20},\qquad
|\log(a/a')|\ge X^{-\zeta}\quad(a,a'\mid c_0,\ a\ne a').
\qquad\text{(8)}
```

The first two hold with probability tending to one by expectation of the log, variance of the distinct count (mean $`4\log t+O(1)`$), and the bounded expected number of repeats. For the third, factor out the gcd of any offending pair. Since the probability of divisibility by an integer $`l`$ in the geometric model is at most $`1/l`$, the probability of a violation on the first event is bounded by

```math
\sum_{g\le e^{t^5}}\frac1g
\sum_{v\le e^{t^5}}\frac1v
\sum_{0<|u-v|\le 2X^{-\zeta}v}\frac1u
\ll t^{10} X^{-\zeta}.
```

We have enlarged the sum after imposing coprimality of $`u,v`$ to compute the least common multiple.

For the lower bound only, truncate $`T`$ to $`T^*`$ by using masks containing a label with scale $`P_j\ge X^{1/4}`$. By (4) the omitted count is at most $`\tau(c_0)2^{(1+\eta)t/4+O(1)}=o((2^K\tau(c_0))^{1/2})`$. The off-mask bound (6) is $`o(2^K\tau(c_0))`$ by taking $`r`$ sufficiently large.

For same-mask different-core terms take a coordinate of scale at least $`X^{1-\zeta}`$ when present. The derivative of the phase difference along this coordinate has modulus $`\gg_\alpha X^{-\beta-\zeta}`$ by (8) and $`|F''(s)|\gg_\alpha X^{-\beta}`$ on $`1\le s\le 2X`$. It is monotone since $`F''`$ is monotone. The first derivative test against (3) bounds the integral by $`O_\alpha(X^{-1+\beta+2\zeta})`$: the amplitude has supremum and total variation $`O(1/P_j)`$. Masks missing all such coordinates have proportion $`\ll 2^{-(1-\eta)\zeta t+O(\log t)}`$ by (4), counting the top suffix. Both savings absorb $`\tau(c_0)`$ by (8). Thus

```math
\mathbb E |T^*|^2=(1+o(1))\,2^K\tau(c_0).
\qquad\text{(9)}
```

### 6. Fourth moments: signed columns

The required bounds are

```math
\mathbb E|T|^4\ll 4^K\tau(c_0)^4\quad(0<\alpha<1),
\qquad
\mathbb E|T^*|^4\ll 4^K\tau(c_0)^2\quad(\alpha>1).
\qquad\text{(10)}
```

Constants may depend on the fixed profile and cutoff constants and on $`\alpha`$. The phases here have two positive rows $`1,2`$ and two negative rows $`3,4`$:

```math
\Phi=F(s_1)+F(s_2)-F(s_3)-F(s_4),
\quad s_i=s(a_i,S_i).
```

Each label produces a column, the subset of rows containing that label. Include an artificial empty column, even if none occurred. Transform each column by flipping membership of rows $`3,4`$.

If two **distinct transformed patterns** are comparable by inclusion, differentiate along the difference of the two corresponding coordinates. All nonzero signed derivatives have the same sign: a row is either unchanged or has its slope equal to its sign, after choosing the appropriate orientation. For comparison with the artificial empty column use just one coordinate. The integration-by-parts observation in §4 applies.

Here is the needed antichain classification. Among columns whose transformed patterns together with the transformed empty column form an antichain:
* Apart from the empty and full columns, there can only be opposite-sign pairs and triples. Indeed singleton and same-sign pair patterns are comparable with the transformed empty column.
* With a triple present there are at most four patterns including the empty one. If there are four, up to switching signs or permuting within each sign, they are exactly

```math
\varnothing,\quad 123,\quad 14,\quad 24
\qquad\text{(11)}
```

where strings denote subsets of rows. To check this, $`123`$ transforms to $`124`$, and the empty pattern to $`34`$. The only other patterns incomparable with both are $`14,24,124`$ in **original** notation; if the second triple $`124`$ occurs, it rules out both pairs.
* Otherwise the six possible patterns are

```math
\varnothing,\quad 1234,\quad
\underbrace{13,24}_{\mathcal U},\quad
\underbrace{14,23}_{\mathcal V}.
\qquad\text{(12)}
```

#### Crossed pairs

Suppose there are two opposite-sign pair columns belonging to different groups $`\mathcal U,\mathcal V`$ in (12), at scales $`j,l`$. Let their variables be $`x,y`$. For instance, for $`13,14`$,

```math
\partial_x\Phi=F'(s_1)-F'(s_3),\qquad
s_1-s_3=y-y_0
```

where $`y_0`$ depends only on the other labels and core choices. The other cases are identical with possible signs. Put $`\beta=\max(2-\alpha,0)`$ for both ranges of $`\alpha`$. The two arguments depending on $`x`$ are at least one. The derivative in $`x`$ is monotone, and its modulus is $`\gg_\alpha X^{-\beta}|y-y_0|`$. The first derivative test followed by integration over $`y`$ gives

```math
|\mathbb E e(\Phi)|
\ll_\alpha
\left(\frac{X^\beta}{P_jP_l}\right)^{1/2}.
\qquad\text{(13)}
```

Indeed the conditional bound is the minimum of one and $`C X^\beta/(P_j|y-y_0|)`$; use its square-root majorant and integrate $`|y-y_0|^{-1/2}`$ against (3). This is uniform in all other labels.

If all columns at scales strictly above some $`r`$ are restricted to (12) and both groups occur there, let $`j\ge l>r`$ be the two maximum scales of these groups in decreasing order. For fixed core choices the number of mask tuples is at most

```math
2\cdot 16^{K_r}\, 6^{K_l-K_r}4^{K_j-K_l}2^{K-K_j}
\le 2\cdot 4^K 16^{K_r}(3/2)^{K_l}2^{-(K-K_j)}.
\qquad\text{(14)}
```

Below or at $`r`$ the labels here are unrestricted. Above $`j`$ only empty and full are possible, and between $`l`$ and $`j`$ at most one pair group remains. Formula (4) gives

```math
(3/2)^{K_l}2^{-(K-K_j)}
\ll \exp\{c_3 l-c_4(m-j)\},
\quad c_3=(1+\eta)\log(3/2)<0.45,\quad
c_4=(1-\eta)\log 2>0.6.
\qquad\text{(15)}
```

#### Case $`0<\alpha<1`$

Given a mask tuple, let $`r`$ be the largest minimum scale index of two comparable distinct transformed columns, assigning the artificial empty column index $`m+1`$. If no comparison exists let $`r=0`$. Columns strictly above $`r`$, together with the artificial empty column, have the antichain property. For $`r>0`$ the directional derivative at the defining comparison is $`\gg_\alpha 1/L`$, and the smaller scale is $`\ge AL e^r`$. Hence for any fixed $`D`$ the integral is $`\ll_{D,\alpha} e^{-Dr}`$. This bound also holds trivially at $`r=0`$.

If there are at most four patterns above $`r`$ including the empty one, there are $`O(16^{K_r}4^{K-K_r})`$ mask tuples at most, since the possible pattern families are finite. Sum the bound $`e^{-Dr}`$, taking $`D=100`$; the result is $`O(4^K)`$ by (4).

Otherwise (12) holds above $`r`$ and both pair groups occur. Interpolating the last bound at $`D=100`$ with (13) with weights $`1/10`$ and $`9/10`$ respectively, we obtain

```math
|\mathbb E e(\Phi)|\ll e^{-10r}\exp\{0.45(m-j-l)\},
```

since $`X^\beta/(A^2 L^2)\ll e^m`$ for fixed cutoff constants. With (14)–(15), the total is

```math
\ll 4^K\sum_{r\ge0}16^{K_r}e^{-10r}
 \sum_{m\ge j\ge l>r}\exp\{-(0.45-c_3)l-(c_4-0.45)(m-j)\}
\ll 4^K
```

where the outer sum runs only up to $`m`$. The last bound follows from (4) and two geometric series. Core choices cost $`\tau(c_0)^4`$, proving the first bound in (10).

#### Case $`\alpha>1`$

Here every retained row has $`s_i\ge X^{1/4}/e`$. If any comparison is possible, the derivative modulus is $`\gg_\alpha X^{(\alpha-1)/4}`$. Arbitrary-order integration by parts makes the total negligible even after counting all $`16^K\tau(c_0)^4`$ tuples.

Assume therefore the antichain property for all columns. Three or fewer patterns give $`O(3^K\tau(c_0)^4)`$ terms, negligible by (8). In (11) row 3 can use only the triple columns, hence $`s_3\le \min(s_1,s_2)+t^5`$ by (8). Along any triple coordinate, $`F'(s_1)+F'(s_2)-F'(s_3)`$ is at least a fixed positive fraction of the sum of the three magnitudes for sufficiently large $`N`$, since all arguments are $`\gg X^{1/4}`$. The §4 observation gives arbitrary power saving again.

In (12) with both groups present use (13)–(15) at $`r=0`$. Since $`X^\beta/(A^2 L^2)\ll e^m X^{-(1-\beta)}`$, summation over $`j,l`$ by the same geometric series (using $`1/2`$ in place of $`0.45`$) gives a total

```math
\ll 4^K\tau(c_0)^4 X^{-(1-\beta)/2}
=o(4^K\tau(c_0)^2).
```

It remains to count paired masks. By symmetry consider $`S_1=S_3`$ and $`S_2=S_4`$. If $`a_1=a_3`$ and $`a_2=a_4`$, there are at most $`4^K\tau(c_0)^2`$ tuples. Otherwise, say $`a_1\ne a_3`$. At any label of pattern $`13`$ at scale $`P_j\ge X^{1-\zeta}`$, the only contributions to the derivative come from that pair. The argument following (8) gives a saving $`O_\alpha(X^{-1+\beta+2\zeta})`$. If no such label exists, in the top suffix each label uses at most three of the four paired patterns, so the proportion of the $`4^K`$ assignments is $`\ll (3/4)^{(1-\eta)\zeta t+O(\log t)}`$. Either saving absorbs $`\tau(c_0)^2`$ by (8). The mismatched second pair is treated with pattern $`24`$. This proves the second bound in (10).

### 7. Conclusion

For every allowed core and profile on our lower events, (7) or (9) and (10) give, by Paley–Zygmund applied to the squared magnitude, a probability bounded below by a positive constant that

```math
|T|\gg
\begin{cases}
2^{K/2}\tau(c_0),&0<\alpha<1,\\
(2^K\tau(c_0))^{1/2},&\alpha>1.
\end{cases}
```

In the second case the discarded part of $`T`$ is uniformly negligible as noted before (9). These moment bounds transfer by the uniform errors from (3). The core and profile requirements have probability bounded below independently of $`N`$, the constructed integers lie below $`N`$, and repeated large labels and the initial Poisson replacement together cost $`o(1)`$ in probability. On genuine divisor samples $`|T|\le2\pi\Delta(n)`$ by integrating $`e(u)-1`$ from zero to each fractional part and subtracting the uniform integral. By $`K=qt+o(t)`$ and (5), the displayed lower scales are $`\exp(b\rho t+o(t))`$ while $`\tau(n)=\exp(bt+o(t))`$. Conditioning back to logarithmic sampling therefore gives the second half of (1). This proves the theorem for every nonlinear power.
