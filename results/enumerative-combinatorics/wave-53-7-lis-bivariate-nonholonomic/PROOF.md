> **ID:** `Wave 53.7` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2026
> **Target / Source:** [arXiv:2609.02220](https://arxiv.org/abs/2609.02220)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Kauers–Wang (2026) cover fixed columns (after Gessel) and the sector k ≥ n/2; retained scope is whole-array nonexistence of a uniform polynomial recurrence in either single shift direction (n alone or k alone), which is the form of D-finiteness Kauers–Wang use, so the full array is not D-finite in their sense. The proof does not rule out mixed-shift recurrences valid on the whole array.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-53-7.md)

---

# No uniform single-direction recurrence for the LIS array

**Original source.** [Kauers–Wang, arXiv:2609.02220, Introduction](https://arxiv.org/html/2609.02220v1#S1)
state that they do not expect a pair of uniform row/column recurrences
for the whole array $`a_{n,k}`$, the number of permutations of length
$`n`$ whose longest increasing subsequence has length exactly $`k`$.
They prove such recurrences on $`k\ge n/2`$. We prove a stronger
obstruction for the full array: **there is no nonzero polynomial
recurrence in the $`n`$ direction alone**, even if it is only required
for $`n\ge k`$ and sufficiently large $`k`$.

**Statement.** Let $`a_{n,k}=\#\{\sigma\in S_n:\mathrm{LIS}(\sigma)=k\}`$ (OEIS A047874), with $`a_{n,k}=0`$ for $`k>n`$.

- **(A)** For every $`k_0`$ there are no polynomials $`p_0,\dots,p_r\in\mathbb C[n,k]`$, not all zero, with $`\sum_{j=0}^r p_j(n,k)a_{n+j,k}=0`$ for all $`k\ge k_0`$ and all $`n\ge k`$ (§§1–3).
- **(B)** For every $`k_0`$ there are no polynomials $`p_0,\dots,p_r\in\mathbb C[n,k]`$, not all zero, with $`\sum_{j=0}^r p_j(n,k)a_{n,k+j}=0`$ for all $`k\ge k_0`$ and all $`n\ge k+r`$ (§4).
- **(C)** For $`k\ge2`$, a recurrence $`\sum_{j\le r}p_j(n)a_{n+j,k}=0`$ ($`n\ge k`$, $`r<k`$, $`\deg p_j\le d`$, not all zero) must have $`d+3r\ge2k+1`$ (end of §4).

Kauers–Wang write (arXiv:2609.02220v1, §1): bivariate D-finiteness of $`a_{n,k}`$ "requires a recurrence of the form $`p_0(n,k)a_{n,k}+\dots+p_r(n,k)a_{n+r,k}=0`$ … as well as a recurrence of the form $`q_0(n,k)a_{n,k}+\dots+q_s(n,k)a_{n,k+s}=0`$", and "we believe that there are no such recurrences that hold for all $`n`$ and $`k`$". Either (A) or (B) proves this, so $`(a_{n,k})`$ is not D-finite on its full domain in that sense (also not "D-finite inside" any region containing all $`(n,k)`$ with $`k\ge k_0`$, $`n\ge k`$, in their terminology). Mixed-shift recurrences valid on the whole array, like their sector recurrences (1)–(2), are not ruled out by this argument.

## 1. An assumed recurrence forces a uniform bound on singular locations

Put $`a_{n,k}=0`$ for $`n<k`$, and assume

```math
\sum_{j=0}^r p_j(n,k)a_{n+j,k}=0\qquad (n\ge k)
```

with polynomials $`p_j`$, not all zero. Define

```math
F_k(t)=\sum_{n\ge 0} a_{n,k}\frac{t^{2n}}{(n!)^2},
\qquad \Theta=t\partial_t,
\qquad q_j(n,k)=p_j(n,k)\prod_{h=1}^j(n+h)^2.
```

Use the operator

```math
L_k=\sum_{j=0}^r t^{2(r-j)}q_j(\Theta/2-j,k).
```

Its coefficient at $`t^{2(n+r)}`$ on $`F_k`$ is the normalized
recurrence. For $`k>r`$, the finitely many low terms with negative
$`n`$ vanish; for $`n<k-r`$ all terms vanish as well. Hence $`L_k F_k`$
can only have powers $`t^{2k},\ldots,t^{2(k+r-1)}`$. Multiplying $`L_k`$
on the left by
$`\prod_{h=0}^{r-1}(\Theta/2-(k+h))`$ annihilates this possible error.
The resulting homogeneous operator $`D_k`$ has order and coefficient
degrees bounded independently of $`k`$. It is nonzero for all but
finitely many $`k`$: a nonzero $`q_j(\cdot,k)`$ gives a nonzero term
on sufficiently high monomials, and different $`j`$'s send a monomial
to distinct powers. The Weyl algebra is a domain, so the extra
left factor cannot kill the operator.

If $`F_k(it)`$ is the Fourier transform of a compactly supported
distribution $`\nu_k`$, changing $`t`$ to $`it`$ and applying inverse
Fourier transform makes the same statement for $`\nu_k`$. Indeed
Fourier transform interchanges multiplication and differentiation
up to nonzero constants. It yields a nonzero ordinary differential
operator with polynomial coefficients and bounded order and coefficient
degrees, uniformly in $`k`$. On any open real interval where its
leading coefficient is nonzero, a distributional solution is smooth
(in fact analytic). For positive order this follows by converting
the equation to a first-order companion system and multiplying by
a smooth invertible fundamental matrix inverse: the resulting
distributional vector has derivative zero. Order zero is immediate.
There would therefore be a **uniform bound on the number of real
points at which $`\nu_k`$ is not smooth**.

## 2. A Fourier representation with many distinct critical values

Write $`u_k(n)=\sum_{j\le k}a_{n,j}`$ for $`n\ge1`$, and set $`u_k(0)=1`$
for $`k\ge1`$. For $`k\ge2`$ the difference $`u_k-u_{k-1}`$ equals
$`a_{n,k}`$ also at $`n=0`$. The classical unitary integral form of
[Gessel's determinant in §§1–2 of the source](https://arxiv.org/html/2609.02220v1#S2)
is

```math
\sum_{n\ge0} u_k(n)\frac{t^{2n}}{(n!)^2}
=\int_{U(k)} \exp\big(t(\mathrm{tr}U+\overline{\mathrm{tr}U})\big)\,dU.
```

For completeness, scalar rotation makes unequal powers of the two traces
orthogonal, and the moment $`\int|\mathrm{tr}U|^{2n}\,dU`$ is
$`\sum_{\lambda\vdash n,\ \ell(\lambda)\le k}(f^\lambda)^2`$ by the
Schur expansion of the tensor power of the defining representation and
Haar character orthogonality. Transposing partitions and invoking RSK
gives $`u_k(n)`$. Thus $`F_k(it)`$ is the Fourier transform of
$`\nu_k=\mu_k-\mu_{k-1}`$, where $`\mu_k`$ is the law of
$`2\mathrm{Re}\mathrm{tr}U`$.

By the Weyl integration formula, $`\mu_k`$ is the pushforward of the
torus density

```math
w(\theta)=\frac{1}{(2\pi)^k k!}\prod_{i<j}|e^{i\theta_i}-e^{i\theta_j}|^2
```

under $`f(\theta)=2\sum_{i=1}^{k}\cos\theta_i`$.
Its critical values are exactly
$`\xi_j=2(k-2j)`$ for $`0\le j\le k`$, and their preimages among
critical points have $`j`$ angles $`\pi`$ and $`k-j`$ angles zero.
They are isolated, nondegenerate critical points of $`f`$ on the
angle torus; the vanishing of the density at some of these points
requires checking the first nonzero stationary term.

## 3. Every one of those values is genuinely singular

Fix $`j`$, let $`p=k-j`$, $`q=j`$, and take a smooth cutoff $`\psi`$
on the real line equal to 1 near $`\xi_j`$, supported in a small interval
containing no other critical value of $`f`$. At each corresponding
critical point use coordinates $`x_i=2\sin((\theta_i-\theta_i^0)/2)`$;
the phase is exactly

```math
f(\theta)=\xi_j-\sum_{i=1}^p x_i^2+\sum_{i=p+1}^{p+q}x_i^2,
```

up to permuting variables. The first nonzero homogeneous Taylor term
of the localized amplitude with the coordinate Jacobian is a positive
constant times

```math
P(x)=\prod_{1\le i<h\le p}(x_i-x_h)^2
\prod_{p<i<h\le k}(x_i-x_h)^2.
```

Indeed, each same-cluster chord gives the indicated square to leading
order, and each between-cluster chord gives constant $`4`$.
The Jacobian is positive at zero and the cutoff is 1 there.

Quadratic stationary phase now gives a nonzero leading contribution
of order $`e^{it\xi_j}t^{-(p^2+q^2)/2}`$ as $`t\to+\infty`$. To check
the coefficient is nonzero, in each cluster of $`m`$ variables the
Vandermonde-square factor is homogeneous of degree $`m(m-1)`$ and
nonnegative, not identically zero. Its Gaussian integral
$`\int e^{-|x|^2}\prod(x_i-x_h)^2\,dx`$ is strictly positive.
Replacing $`1`$ by $`\varepsilon\pm i`$ in the radial Gaussian scales
this integral by $`(\varepsilon\pm i)^{-m^2/2}`$; letting
$`\varepsilon\downarrow0`$ gives the Fresnel coefficient of the
quadratic stationary phase expansion. The two clusters factor,
including an empty cluster with factor 1. The coefficient therefore
has a nonzero magnitude and phase $`e^{i\pi(q^2-p^2)/4}`$, times a
positive constant. All critical points of this given type contribute
the very same coefficient, by permutation symmetry; there is no
cancellation. Away from the critical points, integration by parts
gives rapid decay. It follows that
$`\widehat{\psi\mu_k}`$ is not rapidly decreasing.

If $`\mu_k`$ were smooth in a neighborhood of $`\xi_j`$, choose the
support of $`\psi`$ inside that neighborhood. Then $`\psi\mu_k`$
would be a smooth compactly supported density and its Fourier
transform would be rapidly decreasing, a contradiction. So
$`\mu_k`$ really is singular there, even when the first unsmooth
derivative has large order. The critical values for the $`k-1`$
torus have the opposite parity after division by 2, so the sets of
critical values are disjoint. Thus $`\mu_{k-1}`$ is smooth near
$`\xi_j`$, by the same nonstationary-phase argument with a cutoff
supported away from its critical values. Every $`\xi_j`$ is therefore
a singularity of $`\nu_k`$. There are at least $`k+1`$, contradicting
the uniform bound in §1 for arbitrary large $`k`$.

The theorem rules out any nontrivial uniform polynomial recurrence in
either **single shift direction** ($`n`$ alone or $`k`$ alone) across the full
array, and is consistent with the known sector recurrences and the known
D-finiteness of each fixed column. As written, this argument does **not**
rule out mixed-shift relations of the kind a bivariate D-finite generating
function can satisfy. Prior ingredients are the unitary
moment formula and ordinary stationary phase. The new candidate is
the uniform-order obstruction for this exact two-parameter array.

## 4. The other shift direction is obstructed as well

Suppose instead that $`\sum_{j=0}^r p_j(n,k)a_{n,k+j}=0`$ holds for all
$`n\ge k+r`$, with at least one nonzero polynomial. Then
$`\sum_j p_j(\Theta/2,k)F_{k+j}(t)`$ is a polynomial supported on
the same $`r`$ possible degrees $`2k,\ldots,2(k+r-1)`$ (terms with
$`n<k`$ vanish). Apply the same annihilating Euler polynomial used
above, and take inverse Fourier transforms after replacing $`t`$ by
$`it`$. This gives a relation with polynomial differential operators
of uniformly bounded orders and degrees on the $`\nu_{k+j}`$. Let
$`j_0`$ be the lowest nonzero operator index (unchanged for all
sufficiently large $`k`$). Upon regrouping $`\nu_\ell=\mu_\ell-\mu_{\ell-1}`$,
the least measure index is $`K=k+j_0-1`$; its coefficient operator
is the negative of that first nonzero operator and is nonzero.
Every other measure index is strictly larger.

Choose a critical value $`\xi=2(K-2h)`$ of the smallest measure
$`\mu_K`$ at which the leading coefficient of its operator is
nonzero. Such a value exists for large $`k`$ because there are $`K+1`$
choices and the polynomial degrees are bounded. Localize with a smooth
cutoff supported in a sufficiently small neighborhood of $`\xi`$,
equal to one near it, then Fourier transform the localized relation.
For a differential term of order $`s`$ with coefficient $`c(x)`$,
integration by parts against the cutoff times the Fourier exponential
produces a leading multiplier $`(-it)^s c(\xi)`$ on the stationary
coefficient in §3 (up to the Fourier sign convention), and terms with
fewer powers of $`t`$ or zero leading amplitude. In particular for
$`\mu_K`$, the nonzero highest derivative supplies a nonzero leading
coefficient and cannot be canceled by its own lower-order terms.

More explicitly, when a measure of index $`J`$ has $`\xi`$ as a critical
value, the exponent of its original decay there is
$`(J^2+(\xi/2)^2)/4`$, since $`p+q=J`$ and $`p-q=\xi/2`$.
A smooth amplitude factor depending only on $`f(\theta)`$ cannot
decrease this exponent; it can only annihilate a leading term.
If $`J>K`$ and $`\xi`$ is critical for $`\mu_J`$ then $`J\ge K+2`$ by
parity, so its decay exponent exceeds that of $`\mu_K`$ by at least
$`K+1`$. This dominates any of the bounded derivative orders. If
$`\xi`$ is not critical for $`\mu_J`$, the localized contribution
is rapidly decreasing. Therefore every other measure is too small
to cancel the nonzero leading term from the first measure, a
contradiction. The full array admits no nontrivial uniform
polynomial recurrence in either single shift direction.

**A fixed-column complexity bound.** The same cutoff argument at the
critical values of $`\mu_{k-1}`$ proves singularity there as well, so
$`\nu_k`$ has exactly $`2k+1`$ real singular points for $`k\ge2`$.
Consequently any fixed-column $`n`$-recurrence of order $`r`$ with
coefficients of degree at most $`d`$ in $`n`$, valid on $`n\ge k`$,
must satisfy $`d+3r\ge 2k+1`$. When $`r\ge k`$ this is automatic.
Otherwise the homogeneous $`D_k`$ constructed in §1 has differential
order at most $`d+2r+r`$. Under inverse Fourier transform, the
polynomial coefficients of the transformed operator have degrees at
most that order: a monomial $`t^u\partial_t^v`$ becomes a multiple of
$`\partial_x^u x^v`$, and normal ordering cannot increase the degree
$`v`$. The leading polynomial must vanish at all $`2k+1`$ singularities.

## Prior work and what is new

- Kauers–Wang, arXiv:2609.02220v1 (2026), §1: the question (quoted above), Theorem 1 (recurrences on $`k\ge n/2`$), and Gessel's determinant (their (3)).
- Gessel, *Symmetric functions and P-recursiveness*, J. Combin. Theory Ser. A 53 (1990) 257–285: column-wise D-finiteness and the Toeplitz/Bessel determinant; Rains, *Increasing subsequences and the classical groups*, Electron. J. Combin. 5 (1998) R12: $`\int_{U(k)}|\mathrm{tr}\,U|^{2n}dU=\#\{\sigma\in S_n:\mathrm{LIS}\le k\}`$, the unitary-integral form used in §2.
- Standard analysis: Weyl integration formula, the stationary-phase expansion with a degenerate (homogeneous-polynomial) amplitude (e.g. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 7.7.5), and elliptic regularity of ODEs away from zeros of the leading coefficient.
- **What is new:** the uniform-in-$`k`$ obstruction (A)–(B) and the column bound (C), obtained by showing that the law of $`2\,\mathrm{Re}\,\mathrm{tr}\,U`$, $`U\in U(k)`$, is singular at every critical value $`2(k-2j)`$. No earlier proof was found (verification campaign search, 2026-12).

## Reproducibility

The proof uses no computation (`computation_role: NONE`).
