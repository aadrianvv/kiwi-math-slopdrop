# A mixed Poisson law for the closest divisor ratios

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r309.md)

For an integer $`n\ge2`$, write $`\omega(n)`$ for its number of distinct prime factors and let

```math
A(n)=\frac{3^{\omega(n)}}{\log n},\quad
E(n)=\min_{d<d',\,d\mid n,\,d'\mid n}\log(d'/d).
```

Consider the point process

```math
\Xi_n=\sum_{\substack{a<b,\,ab\mid n\\ (a,b)=1}}\delta_{A(n)\log(b/a)} .
```

It counts **distinct** positive log ratios, not their multiplicities among all pairs of divisors. Dividing out the gcd shows that its first point is $`A(n)E(n)`$.

**Theorem.** As $`n`$ is sampled uniformly from $`2,\ldots,N`$ and $`N\to\infty`$, $`\Xi_n`$ converges to a mixed homogeneous Poisson process on the positive half-line. In particular, for every $`s\ge0`$,

```math
\lim_{N\to\infty}\Pr\big(A(n)E(n)>s\big)
=\mathbb E\exp(-s R f(\mathbf x)). \qquad\text{(1)}
```

The random rate $`R f(\mathbf x)`$ is finite, strictly positive and not almost surely constant. Convergence here includes joint convergence of counts on any fixed finite collection of disjoint bounded intervals $`(a,b]`$, $`0\le a<b`$.

There are two independent random objects in the rate:

* For independent geometric exponents $`V_p`$ with $`\Pr(V_p\ge j)=p^{-j}`$, set $`R=\prod_{p:V_p\ge2}(2V_p+1)/3`$. This product is finite almost surely.
* The sequence $`\mathbf x`$ is a Poisson process of intensity $`dx/x`$ on $`(0,1]`$ pinned to total sum one as defined below. With fresh independent uniform signs $`\sigma_i\in\{-1,0,1\}`$, put

```math
f_h(\mathbf x)=\frac1h\,\Pr_\sigma\left(0<\sum_i\sigma_i x_i\le h\right).
```

Here $`f`$ is the limit in probability of $`f_h`$ as $`h\downarrow0`$ under the pinned law. The appendix cited in §1 proves its existence and strict positivity; a pointwise continuous density is not assumed.

## Prior work and what is new

[Erdős–Hall (1979)](https://www.renyi.hu/~p_erdos/1979-26.pdf) and Maier–Tenenbaum settled the almost-all exponent $`1-\log3`$ of $`\log n`$ in $`E(n)`$; see [Tenenbaum's survey, p. 4](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf#page=4). [Raouj–Stef–Tenenbaum (2011), Theorem 1.1 and Corollary 1.4](https://tenenb.perso.math.cnrs.fr/PPP/RST.pdf#page=2) proved a Gaussian law for the logarithmic fluctuations at scale $`\sqrt{\log\log n}`$ and bounded $`A(n)E(n)`$ up to powers of $`\log\log n`$ off exceptional sets. [Mao–Song](https://arxiv.org/abs/2609.22296) and [Hou–Zhao](https://arxiv.org/abs/2609.26014) study exponents for groups of close divisors. The law here describes joint counts of **distinct ratios** at the microscopic scale after normalization by the actual number of distinct prime factors. A Gaussian law at a growing scale does not imply (1).

The macroscopic prime-size law is the classical Poisson–Dirichlet limit (Billingsley; see [Arratia–Kochman](https://arxiv.org/abs/1401.1553)). For factorial moments in a different setting see [Borgs, Chayes, Mertens and Nair, *Proof of the local REM conjecture for number partitioning I*](https://staff.ie.cuhk.edu.hk/~cnair/pub/papers/comb/REMI-rsa09.pdf). Here the logarithms of primes live at geometrically different scales, the signs are ternary and the limiting intensity is random.

We share a continuous input with [R297](../../results/number-theory-and-additive/r297-coprime-consecutive-divisor-law/PROOF.md). Its arithmetic theorem counts coprime pairs of **consecutive** divisors over all gaps, not this process. Here we instead need convergence of all conditional factorial moments at shrinking thresholds, including the exclusion of singular assignments. We do not assume the arithmetic conclusion of R297.

## 1. Continuous input and notation

We use [R297, Appendix A.1–A.4](../../results/number-theory-and-additive/r297-coprime-consecutive-divisor-law/PROOF.md#appendix-the-continuous-process-and-positivity); references (A.2)–(A.5) below are to that appendix. We recall the definitions and the estimates needed here.

Start with independent $`\mathrm{Pois}(1)`$ counts $`Z_\ell`$ on shells $`(e^{-\ell-1},e^{-\ell}]`$, $`\ell=0,1,\ldots`$. Given the counts, draw independent points with law $`dx/x`$ on their shells, ordered by shell index then sampling order. Denote the shell of point $`i`$ by $`\ell_i`$. To pin the total, integrate all points but the first with these laws, set $`x_1=1-\sum_{i\ge2}x_i`$, and weight by $`1/x_1`$ if this lies in its designated shell, zero otherwise. This defines a finite measure $`Q_Z`$ for each typical count sequence. The pinned law $`Q`$ is the joint measure $`e^\gamma\,d\Pr(Z)\,dQ_Z(\mathbf x)`$, where $`\gamma`$ is Euler's constant. With $`a=0.98`$ and fixed integer $`C\ge1`$, set

```math
 \mathcal G_C:\quad a j-C\le K_j:=\sum_{\ell< j}Z_\ell\le 2j+C\quad(j\ge1).
```

These events exhaust full mass under both laws. They imply $`\ell_i\le(i+C)/a`$ and uniformly summable tails $`\sum_{\ell\ge j}Z_\ell e^{-\ell}\ll_C(j+1)e^{-j}`$, also for finite counts with the inequalities imposed up to the last endpoint. On $`\mathcal G_C`$ the functions $`f_h`$ converge in every finite $`L^r`$, $`r\ge1`$, to $`f`$ under the restricted pinned measure, and $`0<f<\infty`$ almost surely under $`Q`$.

For $`r`$ independent rows of ternary signs write $`w_i=(1,\sigma_{1i},\ldots,\sigma_{ri})^t`$. Take the first column, then each next column increasing rank. Among the first $`k_0`$ columns let the resulting pivot indices be $`1=i_0<i_1<\cdots<i_q`$, $`q\le r`$. By (A.2) this schedule has probability at most

```math
 3^{-\sum_{j=1}^q(i_j-1-j)-(r-q)(k_0-1-q)}.
```

If the affine slice of the final span at first coordinate one contains fewer than $`3^q`$ ternary patterns, the schedule together with this restriction gains a factor $`(1-3^{-r})^{k_0-i_q}`$ for $`r\ge1`$. The pivot matrix has an invertible minor using the total row and $`q`$ sign rows, of absolute determinant at least one.

For infinitely many columns the rank is almost surely $`r+1`$. The integral of $`g(\mathbf x)f(\mathbf x)^r`$ under $`Q`$ restricted to $`\mathcal G_C`$, for a bounded continuous cylinder test $`g`$, is given by (A.5): keep the count weight $`e^\gamma\,d\Pr(Z)`$ on $`\mathcal G_C`$, average over the signs and independently integrate all nonpivot labels with the shell laws. Solve for the pivots so the total is one and the signed sums vanish. The integrand becomes

```math
 \frac{g(\mathbf x)}{|\det(w_{i_0},\dots,w_{i_r})|}
 \prod_{j=0}^r\frac{1_{\{x_{i_j}\text{ in its shell}\}}}{x_{i_j}},
```

taken as zero if a solved point lies outside its shell. Boundary coincidences have measure zero, and the sum over schedules converges absolutely by (A.4).

## 2. An exact weighted sampling formula

Use the temporary normalization $`3^{\omega(n)}/X`$ where $`X=\log N`$ and write $`t=\log X`$. We may include $`n=1`$ with an empty process. For large $`N`$ put

```math
L=\lfloor\log(X/\sqrt t)\rfloor,\quad B=\lfloor\log(X/t^3)\rfloor,\quad
Y=\exp(X e^{-L}).
```

Then $`\sqrt t\le \log Y<e\sqrt t`$. Sample the small part $`D=\prod_{p\le Y}p^{V_p}`$ using the independent geometric variables defining $`R`$. Independently sample a Poisson process on primes $`Y<p\le N`$ with intensities $`1/p`$; write $`\mathcal D`$ for the event of no repeats. The associated point coordinates are $`x_i=(\log p_i)/X`$, ordered in shells as before, with counts $`Z_{\ell,N}`$ for $`0\le\ell<L`$ and $`k=K_L`$ total points, using $`K_j`$ also for these finite prefix counts. Within each shell keep random sampling order. Define

```math
u=X\left(1-\sum_{i\le k}x_i\right)-\log D,\qquad
W_N=Xe^{-u}1_{\{u\ge0\}},\qquad
c_N=\frac{\exp(\sum_{Y<p\le N}1/p)}{X\prod_{p\le Y}(1-1/p)}.
```

Then $`c_N\to e^\gamma`$ by Mertens' theorem. Under weighting by $`c_N W_N1_{\mathcal D}`$, the integer $`D\prod_i p_i`$ has mass exactly $`1/N`$ on each $`n\le N`$ squarefree above $`Y`$, and zero elsewhere. Indeed before weighting, each such choice of exponents and primes has probability $`\prod_{p\le Y}(1-1/p)\exp(-\sum_{Y<p\le N}1/p)/n`$. The omitted uniform mass is at most $`\sum_{p>Y}p^{-2}=o(1)`$.

Given counts, labels within a shell are independent with probabilities proportional to $`1/p`$. The classical prime number theorem with de la Vallée Poussin remainder implies by partial summation

```math
\sum_{p\le\exp v}1/p=\log v+c_0+O(\exp(-c\sqrt v)).
```

Consequently shell means differ from one by $`O(\exp(-c t^{1/4}))`$ and the joint count law can be coupled to $`Z_0,\ldots,Z_{L-1}`$ with error $`O(t\exp(-c t^{1/4}))`$: couple Poisson variables by using a common part of the smaller mean. Label distributions converge for each fixed shell to $`dx/x`$. In the first $`B`$ shells the discrepancy on any interval from $`dx/x`$ is $`O(\exp(-c t^{3/2}))`$ uniformly since $`\log p\ge t^3`$. In the remaining, intermediate shells the probability for a label to be in any interval of normalized width $`h`$ is

```math
O(Xh+e^{-\sqrt t}), \qquad\text{(2)}
```

by summing reciprocals of all integers. The maximum atom for any label above $`Y`$ is $`O(e^{-\sqrt t})`$.

For fixed $`C`$ retain only outcomes satisfying

```math
\begin{split}
&\mathcal G_C\text{ on }1\le j\le L,\qquad k-k_0\le t^{1/4},\qquad k_0=K_B,\\
&\log D\le t^{3/4},\qquad \omega(D)\le t^{1/4},\qquad
R_D:=\prod_{p: v_p(D)\ge2}(2v_p(D)+1)/3\le C. \qquad\text{(3)}
\end{split}
```

No unweighted approximation of a rare event is passed through the factor $`X`$ in $`W_N`$ without a uniform integral bound. We will compute all factorial moments, **including the mass**, on (3), then remove $`C`$ by the mass limit.

On (3) set $`M=3^{k+\omega(D)}`$; for large $`N`$,

```math
\exp(1.04t)\le M\le\exp(3t),\qquad M/3^{k_0}\le 3^{2t^{1/4}}. \qquad\text{(4)}
```

Indeed $`k\ge a L-C`$ and $`a\log3>1.04`$. A reduced ratio (before requiring its logarithm to be positive) is determined by one ternary sign per high label together with a small ratio

```math
b=\prod_{p\le Y}p^{b_p},\qquad |b_p|\le v_p(D),\quad b_p\in\mathbb Z.
```

Either numerator or denominator is allowed to be one. There are $`3^{\omega(D)}R_D`$ choices of small ratio, the numerator and denominator both at most $`D`$. On $`\mathcal D`$ the assignment is unique by factorization, and its normalized log ratio is

```math
M\left(\sum_{i\le k}\sigma_i x_i+\frac{\log b}{X}\right).
```

Keep only positive values.

## 3. Factorial moments and singular assignments

For disjoint bounded intervals in $`(0,\infty)`$ of the form $`(v,w]`$ allowing $`v=0`$, choose arbitrary nonnegative factorial orders. Repeat each interval according to its order to make a list $`I_1,\ldots,I_r`$. The product of the falling factorial counts selects ordered **distinct** assignments with row $`j`$ in $`I_j`$. Conditional on $`D`$ and the counts, sample $`r`$ independent uniform assignments (including their small ratios $`b_j`$). Thus this product is evaluated in expectation by multiplying by $`(M R_D)^r`$ and imposing distinctness and the constraints

```math
M\left(\sum_i\sigma_{ji}x_i+\frac{\log b_j}{X}\right)\in I_j
\qquad(1\le j\le r). \qquad\text{(5)}
```

All expectations below include $`W_N1_{\mathcal D}`$, and can include a bounded test function of the point coordinates and $`R_D`$. The normalization $`c_N`$ is restored at the end.

Use the pivot schedule from §1 for the first $`k_0`$ columns; $`k_0\ge1`$ for large $`N`$ on (3). For a fixed sign matrix and small ratios, conditioning on every label except the $`q+1`$ pivots, we have the bound

```math
\mathbb E_{\mathrm{piv}}\big[W_N1_{\{(5)\}}\big]
\ll_r M^{-q}\prod_{j=0}^q e^{\ell_{i_j}+1}
+O_r(Xe^{-c t^{3/2}}), \qquad\text{(6)}
```

where constants may also depend on the intervals. Retain just the $`q`$ selected independent sign rows. Replace the pivot distributions successively by their continuous densities. For one pivot with all other variables fixed the constraints are intervals and the exponential weight is monotone up to its cutoff, with total variation $`O(X)`$ including the cutoff and restrictions. Hence the discrepancy cost stated in (6). With continuous variables use (A.3), integrating the total with weight $`Xe^{-u}1_{u\ge0}`$, whose integral in the total coordinate is one. The error in (6) is negligible even multiplied by $`(M R_D)^r`$, by (4), and may be averaged over all pivot schedules at once.

Multiply the main term by $`(M R_D)^r`$ and the schedule probability (A.2). The resulting bound on the contribution at that schedule is

```math
\ll_{C,r}\left(\frac{M}{3^{k_0}}\right)^{d_*}
\exp\left(-(\log3-1/a)\sum_{j=1}^q i_j\right),
\qquad d_*=r-q. \qquad\text{(7)}
```

For full rank this is summable uniformly. In particular we can first restrict to a fixed finite range of pivot indices at a cost tending to zero with that range. We show that **all** rank-deficient contributions are $`o(1)`$, uniformly under (3).

Suppose $`q<r`$. If the final affine slice contains fewer than $`3^q`$ ternary points, we have the extra factor $`(1-3^{-r})^{k_0-i_q}`$ in (7). For $`i_q\le k_0/2`$ this is exponentially small in $`t`$; for $`i_q>k_0/2`$ the exponential in (7) itself saves this much. In either case it dominates $`\exp(O_r(t^{1/4}))`$ in (4), even summing over $`O_r((1+t)^r)`$ schedules.

In the remaining case the slice contains exactly $`3^q`$ points. Project to $`q`$ independent sign coordinates: the image contains the entire ternary cube of dimension $`q`$. Each other sign coordinate is an affine function of these $`q`$ coordinates mapping the entire cube into $`\{-1,0,1\}`$. Its coefficients are integers by evaluation at zero and the unit vectors, and the absolute constant term plus the sum of absolute slopes is at most one by evaluation at vertices. Thus at least one row, on the first $`k_0`$ columns, is constant in $`\{-1,0,1\}`$ or equal up to sign to another row.

The contribution of $`u>X/2`$ is $`o(1)`$ even before the pivot bound, by (4) and $`W_N\le Xe^{-X/2}`$ there. Otherwise the first $`k_0`$ labels have sum at least $`1/2-o(1)`$, since all intermediate labels together have normalized size $`O(t^{1/4}t^3/X)`$ and $`(\log D)/X=o(1)`$. So the constant $`1`$ and $`-1`$ cases cannot satisfy (5). For a zero row or rows equal up to sign, take the corresponding relation on the full assignments. If the relation holds also on the intermediate labels, the small log ratio or signed difference of two such logs must have magnitude $`O(X/M)`$. If nonzero it has magnitude at least $`D^{-2}`$, impossible by (3)–(4). If zero, the full row is zero, two assignments coincide, or they are opposite; these are excluded by strict positivity and distinctness.

If the relation fails at some intermediate label, impose the relation from (5) first. It does not involve any of the first $`k_0`$ labels and restricts the chosen intermediate coordinate, given the others in those shells, to an interval of width $`O(1/M)`$, a coefficient of magnitude one or two being nonzero. By (2) this saves a factor $`O(X/M+e^{-\sqrt t})`$ in the main term of (6) and hence (7). This beats $`\exp(O_r(t^{1/4}))`$ and the polynomial number of schedules. This treats the maximal slices and proves the asserted negligible contribution.

All these bounds remain valid after discarding prohibited coincidences of primes: upper bounds only drop their indicator. In the full-rank main term with bounded pivot indices we may in fact omit $`1_{\mathcal D}`$. Coincidences among nonpivots have probability $`O(k^2 e^{-\sqrt t})`$, harmless by the uniform conditional estimate (6). For a coincidence involving a pivot in a fixed bounded range of indices, its shell index is bounded in terms of this range and $`C`$. Its maximum atom is $`O(\exp(-c'X))`$ for some $`c'>0`$, so the union bound remains negligible even multiplied by $`X(MR_D)^r`$. Distinct assignment rows are automatic in full rank.

## 4. The full-rank limit and the environment

For a bounded continuous cylinder function $`g`$ of $`(\mathbf x,R_D)`$, let $`\mathcal M_{N,C}(g)`$ denote the expectation on (3) of the product of factorial counts times $`g`$, under the finite measure with weight $`c_NW_N1_{\mathcal D}`$. Pad the point sequence by zeros after the last label. We claim

```math
\lim_{N\to\infty}\mathcal M_{N,C}(g)=
\mathbb E_{Q,R}\left[1_{\mathcal G_C}1_{\{R\le C\}}\,
g(\mathbf x,R)\,(R f(\mathbf x))^r\right]\prod_{j=1}^r |I_j|. \qquad\text{(8)}
```

Here are the approximation details. By (6)–(7) and the rank-deficiency estimates, all conditional contributions averaged over assignments are bounded uniformly on (3), also for $`r=0`$. Thus we may replace the distribution of the shell counts by the first $`L`$ coordinates of the independent mean-one sequence using the coupling of §2, while keeping the actual conditional prime laws. With these coupled counts the finite $`\mathcal G_C`$ event tends to $`\mathcal G_C`$. The further restriction $`k-k_0\le t^{1/4}`$ fails with probability $`o(1)`$ since the mean there is $`O(\log t)`$. The restrictions on $`\log D,\omega(D)`$ likewise fail with probability $`o(1)`$ by the independent geometric model and Mertens' estimates, giving expectations $`O(\sqrt t)`$ and $`O(\log t)`$ respectively. $`R_D=R`$ eventually almost surely since only finitely many prime exponents exceed one. These statements concern the unweighted variables **after** the uniform integral bound.

By uniform approximation it suffices to consider polynomial tests in finitely many coordinates and the last variable on $`[0,1]^{\mathbb N}\times[0,C]`$. Fix a bounded range of pivot indices and use only full rank. As in (6), replace the pivot labels by continuous ones: the polynomial test leaves the one-variable variation $`O_g(X)`$, and $`X(MR_D)^r e^{-c t^{3/2}}=o(1)`$. In the resulting integral over the pivots use the variables $`u`$ and

```math
y_j=M\left(\sum_i\sigma_{ji}x_i+\frac{\log b_j}{X}\right)\in I_j .
```

The Jacobian cancels $`X M^r`$ up to the factor $`1/|\det(w_{i_0},\ldots,w_{i_r})|`$. This leaves $`R_D^r e^{-u}\,du\,dy_1\cdots dy_r`$ times the evaluated shell densities, test and determinant factor, with $`u\ge0`$.

Couple the signs using one infinite matrix, and the nonpivot labels by common independent uniform quantiles in the corresponding shells. For each fixed label the actual law tends to the continuous law; along the coupled sequence this gives almost sure convergence at all fixed indices. On $`\mathcal G_C`$ the uniform tails from §1 give convergence of the nonpivot totals and signed sums. For fixed $`u,y_1,\ldots,y_r`$, the total right-hand side tends to one and the signed right-hand sides to zero, uniformly over the allowed small ratios since $`|\log b_j|\le\log D\le t^{3/4}`$. The solved pivot coordinates therefore converge to the solution in (A.5). As in §1, boundary coincidences have probability zero in the limit. Thus the integral converges to (A.5) integrated in the nonpivots, with $`g(\cdot,R)`$ in place of $`g`$, and multiplied by $`R^r\prod_j|I_j|`$ since $`\int_0^\infty e^{-u}du=1`$. For bounded pivot indices all evaluated densities are bounded in terms of $`C`$ and the index cutoff. This justifies dominated convergence; restrictions failing with probability $`o(1)`$ can equivalently be handled by subsequences with almost sure eventual validity. Removing the pivot cutoff by (A.4) and (7), integrating over counts and the independent geometric variables, and restoring $`c_N\to e^\gamma`$, gives (8) by §1.

## 5. Identification and removal of the truncation

For $`r=0`$ formula (8) gives the limiting finite environment measure: the restriction of the independent $`Q,R`$ law to $`\mathcal G_C,\ R\le C`$, projected to $`(\mathbf x,R)`$. For fixed $`C`$, joint laws of this environment and the finite list of counts are tight: the environment lies in a compact product and first moments of counts are bounded. Along any weakly convergent subsequence the mixed factorial moments with continuous cylinder tests converge to those of the limit by uniform integrability, using (8) also at higher orders. Cylinder tests determine finite measures on the compact product. Thus under the limiting finite measure, conditional on the environment, **all** joint factorial moments of the counts equal those of independent Poisson variables of means

```math
R f(\mathbf x)|I| .
```

Here each interval is listed once with its requested factorial order. The function $`f`$ can be taken measurable in the coordinates $`\mathbf x`$ alone by its construction from $`f_h`$. The conditional laws are determined: expand the generating function at $`1`$ with nonnegative increments by monotone convergence, obtaining the finite exponential generating function of the independent Poisson laws. This conditional step avoids any assumption that the unconditioned moments of the random rate determine its law. All subsequential limits are consequently the same. The countable family of integer multi-orders may be handled on a common full-measure set of environments.

The mass in (8) for $`r=0,g=1`$ tends to one as $`C\to\infty`$. The finite weighted measure before (3) omits only $`o(1)`$ of the uniform integer mass. Thus for any bounded test of the counts the effect of the restriction can be made arbitrarily small, proving the untruncated mixed Poisson limit. Finally $`\log n/X\to1`$ in probability. Replacing the temporary normalization by $`A(n)`$ preserves the count limit: squeeze the intervals between ones with endpoints enlarged or shrunk by factors tending to one, and use that the limiting random rate is finite so that fixed endpoints have no atoms. This includes intervals $`(0,s]`$ and proves (1). These count limits also give convergence in the vague topology: on each bounded interval the counts are tight, so one can approximate any continuous compactly supported test by interval step functions with error bounded by the uniform approximation error times such a count.

By §1 the factor $`f(\mathbf x)`$ is finite and positive almost surely. The geometric factor is nonconstant: with positive probability all exponents are at most one, and with positive probability the exponent of two alone is at least two. Since it is independent of $`f(\mathbf x)`$, their product cannot be constant.
