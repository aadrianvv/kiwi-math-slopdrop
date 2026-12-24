# An expected polynomial-time construction

Algorithmic addendum to [Small-alphabet synchronization strings and
short twins via permutation tails](APPLICATIONS.md). All notation
and numbered equations refer to that note unless otherwise specified.

For rational $0<\epsilon<1$ and positive $n$, the finite-length version
of (S) admits a Las Vegas construction in expected time polynomial in
$n$, $1/\epsilon$ and the input bit length. In particular no search over
the support of a permutation law, nor any computation of an optimal
distribution, is needed. The constants are not intended for practice.

## 1. Sampling and a rational tail majorant

Construct the permutation laws in §§4–5 recursively. Alongside each law
$\mu_m$ compute a nonincreasing step function $P_m(u)$ on $u\ge0$,
constant on intervals $[j,j+1)$ for integers $j$, zero on $[m,\infty)$,
and with rational values. We require
$$
 Q_{\mu_m}(u)\le P_m(u),\qquad
 \widetilde G_m:=\int_0^\infty\sqrt{P_m(u)}\,du\le C m^\gamma.
$$
For $m\le2^{4096}$ use the identity permutation and the indicator of
$[0,m)$.

For larger $m$ choose $p,r,s,t$ as in §§4–5. The ranges there have
constant slack. For example compute an integer between
$A=(4m/\kappa)^\gamma$ and $2A$ and then find a prime between that
integer and twice it by trial division. An integer in $[A,2A]$ can be
obtained by taking a relative-$1/8$ approximation, multiplying by $4/3$
and rounding up. For $r$, round a relative-$1/8$ approximation to
$\sqrt{\kappa p^\lambda}$ times $4/5$ down. At these sizes the rounding
errors are harmless. The fixed algebraic exponents can be approximated
by rationals to additive error $1/(100\lceil\log_2(4m/\kappa)\rceil)$
with denominator $O(\log m)$ by rational bisection on $\sqrt{217}$.
Integer powers and root bisection then give the claimed relative
precision, all in polynomial time.

For $0<z\le1$ rational let $b(z)$ be the smallest integer power of
two at least $\sqrt z$ (allow negative exponents); put $b(0)=0$.
This is computable by squaring and satisfies
$\sqrt z\le b(z)\le2\sqrt z$. Enumerate $a\in\mathbb F_p$ giving
injective grids in §3. For each such $a$, enumerate all nonzero slopes
and offsets to compute $H_{X_a}(d)$ and minimize
$$
  \sum_{j=0}^{s-1} b\big(\Pr_d(H_{X_a}(d)>j)\big)
$$
over these grids. This is polynomial in $p$. The slope integral (1)
for the selected $X$ is at most twice the bound in §3, since
$H_X$ is integer-valued.

Use the recursively sampled law on $p$ letters for the primary order.
Every tie class uses the separate [explicit mean construction](SHARP.md),
**not** the recursive tail law. Index, primary order and tie classes are
sampled independently. Use a fixed subalphabet restriction and a fixed
relabelling for every draw of $\mu_m$.

Take the integer threshold $R'=2048s\lceil p^{1/3}\rceil$, which is at
least the threshold of (4) and at most twice that value. For integers
$0\le j<m$ compute
$$
 P_m(j)=\min\left(1,\,
 \Pr_d(4pH_X(d)>j)+p^{-1}P_p(\lfloor j/R'\rfloor)+p^{-7}\right).
$$
This dominates the conditional tails by the event inclusions of §4
and by restriction. The integral of the square root is bounded by the
same proof as (6), replacing $C_H$ by $2C_H$ and the coefficient $2048$
by $4096$. Indeed $P_p(\lfloor j/R'\rfloor)=P_p(u/R')$ for
$j\le u<j+1$, since $R'$ is a positive integer. The contraction
factor in §5 is then at most $2^{-23}$, so $\widetilde G_m=O(m^\gamma)$.

There is only one recursive tail-law call per draw, at $p<m$, and
all other samplers use the explicit prime-cube restriction. All table
entries have polynomial bit length: at a given recursion level the
new denominators divide a common multiple obtained by multiplying the
previous level's common denominator by $p^7(p-1)$. The grid search,
sampling, sorting, and table construction are polynomial in $m$,
with ordinary rejection sampling for uniform finite random choices.

## 2. Selecting the alphabet

Put
$$
 E_m=\sum_{j=0}^{m-1} b(P_m(j)).
$$
Then $1\le\widetilde G_m\le E_m\le2\widetilde G_m=O(m^\gamma)$.
Use only dyadic thresholds $E_m\le2^h<m$, with rational bounds
$\rho_h=P_m(2^h)$, ignoring zero probabilities.
The half-dyadic argument of §7 gives
$\sum 2^h\sqrt{\rho_h}\le2 E_m$ and $\sum\sqrt{\rho_h}\le2$.
Thus $D=2^{20}$ suffices in §6, since
$64(256e/D)/(1-256e/D)<1/4$. The analogue of (7) for $l$ blocks
is bounded above by $l A_m$, where $A_m=(4+4D) E_m$.
Starting with $m=2$, double until
$$
 6 A_m < \epsilon m .
$$
This occurs for $m=O(\epsilon^{-1/(1-\gamma)})$.
This selection uses only computable quantities, not the implicit
asymptotic constants.

## 3. Finding and resampling violations

Use $N=\lceil n/m\rceil$ independent labels with law $\mu_m$.
The list events of §6 may be exponentially numerous; finding a
violated one is nevertheless polynomial.

For each retained threshold and interval $J$ of block positions,
mark all cells $(a,b)\in J^2$ with $a\ne b$ and
$L(Z_a,Z_b)>2^h$. Compute the largest number of marked cells on
a unit northeast path across the square by the recurrence “current
mark plus the larger predecessor score”. Any monotone list of
distinct pairs lies on such a path, and the marks on any such path
form such a list. Hence this maximum is exactly the required list
maximum. If it exceeds $D|J|\sqrt{\rho_h}$, recover its marked cells.
These form a violated event even if their actual support spans a
shorter interval. Conversely any violated event is detected on the
interval spanned by its support. Comparisons can be made exactly
by squaring. Testing $L$ uses ordinary common subsequence dynamic
programming.

Resample just the independent permutation labels in the support of
a detected event and repeat. The product-space bound of
[Moser and Tardos, Theorem 1.2](https://arxiv.org/pdf/0903.0544#page=3)
applies with the declared scopes and dependency graph of §6. Each
event $E$ has expected resampling count at most $x_E/(1-x_E)$.
Summing the per-index weight bound over all indices gives
$\sum_E x_E\le N/4$, with every $x_E\le1/4$, so the expected total
number of resampling steps is at most $N/3$. Each step, including
the scan, uses expected polynomial time in $N,m$. Initial sampling
and the last scan are polynomial as well. Attach the parity bit
and output the prefix of length $n$. By $6A_m<\epsilon m$ it satisfies
the strict synchronization inequality. No probability of outputting
an invalid word is allowed.

