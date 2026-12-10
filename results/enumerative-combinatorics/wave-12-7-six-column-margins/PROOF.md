> **ID:** `Wave 12.7` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2023
> **Target / Source:** [OEIS A172572, Kotesovec/Bala](https://oeis.org/A172572)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# Balanced binary arrays: asymptotic and prime-square congruence

Let $`a(n)`$ count $`3n\times 6`$ binary matrices with each row
sum 2 and each column sum n ([OEIS A172572](https://oeis.org/A172572)).
We prove both Kotesovec's 2023 asymptotic conjecture and Bala's
2024 prime-square conjecture:

```math
a(n)=\frac{\sqrt3\,5^{5/2}}{128\pi^{5/2}}\,
\frac{15^{3n}}{n^{5/2}}\!
\left(1-\frac{145}{288n}+O(n^{-2})\right),
\qquad a(p)\equiv90\pmod{p^2}\quad(p\text{ prime}).
```

In fact $`a(np^r)\equiv a(np^{r-1})\pmod{p^{r+1}}`$ for all
$`n,r\ge1`$. Bala's stronger exponent $`2r`$ is not proved here
for $`r>1`$. The [posted Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/123322)
addresses the separate recurrence, not these two targets in its
stated theorem. Priority is not certified.

## Coefficient congruence

Let $`P`$ be any multilinear polynomial with all coefficients in
$`\{0,1\}`$. For a prime $`p`$, write $`P(x)^p=P(x^p)+pR(x)`$.
Every exponent of $`R`$ is at most $`p`$ in each variable and
no exponent vector is entirely divisible by $`p`$.
Indeed to create such a vector in $`P^p`$, every selected
monomial must be the same binary exponent vector, coordinate
by coordinate. Its only contribution is canceled by $`P(x^p)`$.

For integral $`k\ge1`$ and nonnegative vector $`\alpha`$, compare
the coefficients of $`x^{p^r\alpha}`$ in $`P(x)^{kp^r}`$ and
$`P(x^p)^{kp^{r-1}}`$. Expand using $`b=kp^{r-1}`$.
The $`h=1`$ term of
$`\sum_h\binom b h p^h R^h P(x^p)^{b-h}`$
has zero coefficient by the support property.
For h≥2, the prefactor has valuation at least
$`r-1+h-v_p(h)`$, using
$`h\binom b h=b\binom{b-1}{h-1}`$. This is at least $`r+1`$
except for $`p=2,h=2`$. If $`r=1,p=2`$, that term includes
$`p^2`$ directly. If $`r\ge2,p=2`$, compare its coefficient
modulo 2: $`R(x)^2=R(x^2)`$; after halving exponents the
remaining term is $`[x^{2^{r-1}\alpha}]R(x)P(x)^{b-2}`$.
Here $`b-2`$ is even and the target exponent vector is even,
so the coefficient vanishes, again by the support property.
The claimed $`p^{r+1}`$ follows.

Apply this to $`P=\sum_{i<j}x_ix_j`$, $`k=3n`$,
and $`\alpha=(n,n,n,n,n,n)`$, since $`a(n)=[x_1^n\cdots x_6^n]P^{3n}`$.
The value $`a(1)=90`$ follows because the three pairs partition
six positions into a matching, with $`15`$ matchings and $`3!`$
orders. The first conjecture then follows from $`n=r=1`$.

## Asymptotic, including the first correction

More generally use $`m`$ columns, k ones per row with $`0<k<m`$,
and $`T`$ rows, with $`Tk/m`$ integral. Put $`d=m-1`$.
An independent uniform k-subset in each row gives the count as
$`\binom mk^T`$ times the central probability for the first d
column sums. Their single-row covariance is
$`\Sigma=C(I-J/m)`$ with $`J`$ the all-ones matrix and
$`C=k(m-k)/(m(m-1))`$; hence $`\det\Sigma=C^d/m`$.
Differences of row vectors generate the full lattice in the
first d coordinates: swap an included column for the last column
while holding the remaining $`k-1`$ choices fixed. Fourier
inversion therefore has a unique maximal-modulus point on
the torus, at zero.

For centered projected row $`Y`$, write $`\kappa_j(z)`$ for
the jth cumulant of $`z^\top Y`$. Scale the Fourier variable by
$`T^{-1/2}`$. The leading integrand is
$`e^{-z^\top\Sigma z/2}`$, and its relative order-$`T^{-1}`$
term is $`\kappa_4(z)/24-\kappa_3(z)^2/72`$.
Odd terms integrate to zero. To justify the error $`O(T^{-2})`$
relative to the leading Gaussian integral, outside a fixed
neighborhood the integrand is exponentially small, and after
scaling the region $`\|z\|>T^{1/30}`$ inside that neighborhood
has a Gaussian tail. Inside this ball expand the log-characteristic
function through degree five and the exponential through order
$`T^{-3/2}`$. The discarded terms are bounded by $`T^{-2}`$
times a fixed polynomial in $`\|z\|`$ under a Gaussian envelope;
the terms at $`T^{-1/2}`$ and $`T^{-3/2}`$ are odd.

Let $`Z`$ be Gaussian with covariance $`\Sigma^{-1}`$, and
take independent centered rows $`Y,Y'`$.
The fixed-size row condition gives $`Y^\top\Sigma^{-1}Y=d`$.
The bilinear $`U=Y^\top\Sigma^{-1}Y'`$ is
$`(J_0-k^2/m)/C`$, where $`J_0`$ is the intersection size
of two independent k-subsets. This follows by restoring the
omitted coordinate as minus the sum of the others.
Gaussian moments give

```math
\mathbb E\kappa_4(Z)=3d^2-3d(d+2)=-6d,\qquad
\mathbb E\kappa_3(Z)^2=9d^2\mathbb EU+6\mathbb EU^3=6\mathbb EU^3.
```

Thus the general central probability is

```math
\frac{\sqrt m}{(2\pi TC)^{d/2}}
\left(1+\frac{-d/4-\mathbb EU^3/12}{T}+O(T^{-2})\right).
```

For $`m=6,k=2`$, $`J_0=0,1,2`$ with probabilities
$`6/15,8/15,1/15`$, and $`U=-5/2,5/4,5`$.
Hence $`\mathbb EU^3=25/8`$ and the correction per T is
$`-145/96`$; taking $`T=3n`$ gives the displayed formula.
