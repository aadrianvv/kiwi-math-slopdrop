> **ID:** `Wave 37.3` · **Category:** Result on Externally Posed Problem
> **Field:** Number theory and additive combinatorics · **Source Year:** 2024
> **Target / Source:** [MathOverflow 481912](https://mathoverflow.net/q/481912)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/weighted_fractional_sums.py`](checks/weighted_fractional_sums.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits the Left to Solve / open-math-agents Lean proof of C(3)=ζ(2)/2 (2026-11-29) and Cohen’s 2024 MO conjectured C_m; retained scope is the general-m limit (Cohen's formula), K_m, the parity correction, and the quantitative error bounds.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-37-3.md)

---

# Weighted fractional-part and nearest-integer sums: exact constants and parity

**Published target.** [Babar, MO481912 (2024)](https://mathoverflow.net/questions/481912/asymptotic-behavior-of-weighted-sums-involving-the-fractional-part-function)
asks for a limit of weighted fractional-part sums, its extension to
all integer exponents m≥3, and estimates on four related families.
We prove the principal conjecture, with the exact Cohen constants,
and give a single asymptotic theorem for all four families. The two
alternating claims are false as written: a factor (−1)^n is necessary
when m≥2. For the unalternated nearest-integer and corrected alternating
nearest-integer sums we prove error O_m(n^(3/10)); equality of their
optimal exponent with the unknown divisor exponent is not asserted.

Let S_m,T_m use F(y)={y} and U_m,V_m use F(y)=||y||, all on 1≤k<n
at y=n/k with weight (1−k/n)^−m; T and V insert (−1)^(k−1).
Let Δ be the Dirichlet divisor summatory error and put
R(n)=1+|Δ(n)|+|Δ(n/2)|+log n. For fixed m, the precise formulas are:

- S_0=(1−γ)n+O(R(n)), S_1=n+O(R(n)).
- U_0=log(4/π)n+O(n^(3/10)), U_1=log(2)n+O(n^(3/10)).
- For m≥2 the unalternated prefixes are
  Σ_(s=2)^(m−1) ζ(s)n^s+n log n, with the additional term −C_m n
  for S_m and −K_m n for U_m. Errors are O_m(R(n)) and
  O_m(n^(3/10)), respectively.
- Write H_j=Σ_(i=1)^j 1/i, H_0=0. The constants for m≥2 are

      C_m = H_(m−2)−1 + 1/(m−1) Σ_(s=2)^(m−1) binom(m−1,s) ζ(s),
      K_m = H_(m−2)−1−γ+log π
            + 2 Σ_(s=2)^(m−1) binom(m−2,s−1) D_(s−1)/(s(s−1)),
      D_1 = 2 log 2,    D_r = (2^r−2) ζ(r) for r>1.

  Empty sums are zero. In particular C_2=−1, C_3=ζ(2)/2,
  K_2=log π−1−γ.
- For both alternating families the prefix, empty at m=0 and 1, is

      (−1)^n Σ_(s=1)^(m−1) η(s)n^s,

  with the same respective O_m(R(n)) and O_m(n^(3/10)) errors.

## Removing the endpoint singularity

For F either function, let P_m(x)=Σ_(s=1)^(m−1)(1−x)^−s for m≥1
(empty at m=1), P_0=0, and let G_m(x)=(1−x)^−m F(1/x)−P_m(x).
For m≥1, near x=1 both F(1/x) equal 1/x−1, so that G_m(x)=1/x
exactly by the finite geometric-series formula. The function G_m−G_0
is bounded, and on [1/n,1] its total variation is O_m(log n):
near zero its oscillatory part has size O(x), jumps of size O(1/j)
at reciprocals of integers in the fractional case, and its smooth
derivative is O(1/x) between breakpoints (the half-integer breakpoints
for the continuous nearest-integer case are harmless). Elsewhere its
variation is bounded because the singularity has been removed.
A Riemann sum for G_m−G_0 therefore differs from n times its integral
by O_m(log n); the first mesh cell contributes only O_m(1).
The corresponding alternating sum has size O_m(log n) by grouping
neighboring terms and using total variation. Thus the unweighted
base errors transfer to all fixed m.

Summation of the removed P_m uses n^s H_(n−1)^(s).
For s≥2 this is n^sζ(s)−n/(s−1)+O_s(1); for s=1 it is
n log n+γn+O(1). Substitution j=n−k in the alternating case yields
(−1)^n n^s Σ_(j<n)(−1)^(j−1) j^−s=(−1)^n n^sη(s)+O_s(1).
The parity discrepancy alone disproves the source's T_m and V_m
formulas on odd n, for every m≥2.

## The four base estimates

Set A(x)=Σ_(k≤x){x/k} for real x≥1. The divisor identity
A(x)=x H_floor(x)−Σ_(r≤x)d(r) gives
A(x)=(1−γ)x−Δ(x)+O(1), so S_0=A(n) and T_0=A(n)−2A(n/2).
The end value at k=n is zero.

For nearest-integer distance use its absolutely convergent Fourier
series with constant 1/4 and coefficients O(h^−2) (two integrations
by parts of the triangular wave). The needed exponential-sum inputs,
uniformly for t=hn≥1, are
     
```math
\sum_{1 \le k<n} e(t/k) - \int_0^n e(t/u) du = O(t^{3/10}), \\
\sum_{1 \le k<n} (-1)^k e(t/k) = O(t^{3/10}),
```

where e(z)=exp(2πiz). On each dyadic block [K,2K] below 2√t
use the classical second and third derivative bounds (linear shifts
do not affect these derivatives). The second derivative estimate
gives O(√(t/K)+K^(3/2)/√t), bounded by O(√(t/K)) when K≤2√t.
The [third derivative test](https://doi.org/10.1016/j.indag.2015.11.009)
gives O(t^(1/6)K^(1/3)+t^(−1/6)K^(7/6)), bounded by the first of
these terms when K≤t^(2/5). Sum the third-test bound below t^(2/5)
and the second-test bound above it, up to 2√t; both geometric sums
are O(t^(3/10)). The unalternated integral below 2√t is O(1)
by monotone first-derivative integration (including the improper
limit at zero).

Above 2√t the alternating phase derivative lies between 1/4 and 1/2
when the phase is t/u+u/2, so the first-derivative sum estimate gives
O(1). In the unalternated case, where |d(t/u)/du|≤1/4, the sum equals
the integral up to O(1). Here this last estimate can be seen directly
from the Euler summation remainder ∫ψ(u) d e(t/u), besides bounded
endpoint terms. Expand the mean-zero sawtooth ψ in its Fourier
series. For each nonzero integer ℓ, integration by parts of the
integral with phase t/u+ℓu bounds it by O(1/|ℓ|), since
g'/(g'+ℓ) is monotone and bounded by O(1/|ℓ|) when g=t/u.
The sawtooth coefficient is O(1/|ℓ|), giving a summable series
(use finite Cesàro sums first). This proves the claimed inputs.
The negative Fourier frequencies have the same bounds by conjugation.
Summing h^(−2)(hn)^(3/10) yields O(n^(3/10)) in each family.

The unalternated main term is n∫_0^1 ||1/x|| dx. Integrate by parts
on 1≤y<∞ after y=1/x, separately on each side of the midpoint
of [j,j+1]. The contribution from that interval is
log((j+1/2)²/(j(j+1))). The Wallis product or Stirling's formula
gives sum log(4/π). The alternating constant-frequency term is
bounded, so V_0 has no linear term.

## Computing the endpoint-subtracted integrals

Let h_m=∫_0^1 G_m. When F={·}, the integral for m=1 is 1:
write G_1=1/x−(floor(1/x)−1)/(1−x), and integrate from 1/N to 1.
The sum of −log(1−1/j) for j=2,…,N telescopes to log N, yielding
−(N−1)log(1−1/N) after cancellation. For m≥1,
   
```math
G_{m+1} - G_m = -x(1-x)^{-(m+1)}\bigl(1/x - 1 - F(1/x)\bigr).
```

For F={·}, the last bracket counts integers j≥2 with j≤1/x.
For m=1, integrating the difference gives −γ from
Σ_(j=2)^N [1/(j−1)+log(1−1/j)]=H_(N−1)−log N.
For m≥2, interchange the nonnegative summation and integration
after removing the minus sign. In each inner integral substitute
z=x/(1−x) to obtain the integral of z(1+z)^(m−2) from 0 to 1/(j−1).
It follows that h_(m+1)−h_m=−Σ_(s=2)^m binom(m−2,s−2) ζ(s)/s.
Sum this recurrence from h_2=1−γ and use the hockey-stick identity.
The result, combined with the singular harmonic sum, is C_m above.

For F=||·|| and m=1, h_1=∫_1^∞||y||/[y(y−1)]dy=log 2.
Indeed integrate by parts with primitive log(y−1)−log y on every
[j,j+1]. The difference of the integrals of log y over the right
and left half of the unit interval telescopes from j=0 to infinity;
the j=0 difference is log 2 and the remote difference tends to 0.
To obtain h_2, subtract from its fractional-part value 1−γ the sum
of the integrals of (2y−2j−1)/(y−1)^2 on j+1/2≤y≤j+1, j≥1.
The j-th integral is 2log(j/(j−1/2))−1/j. Their sum is
log π−γ by the central-binomial asymptotic, giving h_2=1−log π.

For m≥2, y−1−||y|| has derivative 2 on the right half of each
[j,j+1] and derivative 0 on the left half, starting at zero at y=1.
Use this integral representation in the formula for G_(m+1)−G_m
and reverse integration order. The same substitution z=x/(1−x)
replaces each inner integral by the integral of z(1+z)^(m−2)
from 0 to 1/(y−1). Now sum over right half-intervals in y. For s≥2,
   
```math
\begin{aligned} \sum_{j\ge 1} \int_{j+1/2}^{j+1} (y-1)^{-s}\,dy &= \frac{1}{s-1}\sum_{j\ge 1}\bigl[(j-\tfrac{1}{2})^{1-s} - j^{1-s}\bigr]\\ &= \frac{D_{s-1}}{s-1}. \end{aligned}
```

Consequently h_(m+1)−h_m=−2Σ_(s=2)^m binom(m−2,s−2)D_(s−1)/(s(s−1)).
Sum from h_2 and substitute the harmonic-term constants to obtain K_m.
The formula for D_1 is the harmonic doubling identity and for r>1
follows by restricting the zeta series to odd integers.

## Prior work and what is new

- **Source.** The question is [MathOverflow 481912](https://mathoverflow.net/q/481912)
  (Babar, 6 Nov 2024): the limit C(3)=ζ(2)/2, the existence of C(m) for m≥3 with an
  error exponent θ_m, and the four-family conjecture "PS 2" with numerical K_2, K_3, K_4.
  The closed form of C_m is H. Cohen's numerical conjecture (answer of 13 Nov 2024 on the
  same page; C(4) first in a comment). No answer on the page proves any of it.
- **The case m=3 was proved before this writeup.** The m=3 limit ζ(2)n+log n−S_3(n)/n→ζ(2)/2
  was proved in Lean 4 at Left to Solve, [lefttosolve.com/p/mo-481912](https://lefttosolve.com/p/mo-481912)
  (credited to @xor2k, 2026-11-29, open-math-agents pull request 76175; Lean name
  `OMA.S_mo_481912.main`, formal statement `statements/mo-481912.lean`). That page also
  labels the statement a "known result … already proved in the literature" without naming
  the literature; the campaign could not trace such a publication.
- **Standard ingredients.** Dirichlet's divisor identity for A(x); the moments
  ∫_0^1 t^j{1/t}dt = 1/j−ζ(j+1)/(j+1) quoted in the question (Riemann-sum versions are e.g.
  Alabdulmohsin, *Arab. J. Math.* 7 (2018) 1–8, Thm. 3, arXiv:1701.04883); van der Corput's
  second- and third-derivative tests in the form NΛ^(1/6)+N^(1/2)Λ^(−1/6) (Titchmarsh,
  *The Theory of the Riemann Zeta-Function*, Thms. 5.9 and 5.11; explicit version in
  O. Robert, *Indag. Math.* 27 (2016) 559–589); the Kusmin–Landau / Euler-summation
  first-derivative estimate; Wallis's product; finite harmonic tails. The value
  ∫_0^1‖1/x‖dx=log(4/π) is classical.
- **What this writeup adds.** The endpoint subtraction G_m that reduces every fixed m to the
  unweighted base sums with an O_m(log n) loss; hence C(m) for all m≥3 (confirming Cohen's
  formula) with error O(1+|Δ(n)|+|Δ(n/2)|+log n), the closed forms of K_m, the parity
  correction (−1)^n for T_m and V_m (the source's T_m, V_m formulas fail for odd n and
  every m≥2), and the O(n^(3/10)) bounds for the nearest-integer families. Targeted searches
  by source/title and nearest-integer terms, and the campaign's searches (see the review
  report), found no earlier general-m result.

All four displayed formulas are asymptotic for fixed m, not uniform in m. The optimal error
exponent of the nearest-integer families is not claimed.

## Reproducibility

Computation role: **SANITY-ONLY** (the proof uses no computation). From the repository root:

```
python3 results/number-theory-and-additive/wave-37-3-weighted-fractional-and-nearest-sums/checks/weighted_fractional_sums.py
```

Requires `mpmath`. It evaluates S_m, T_m, U_m, V_m exactly (35-digit arithmetic) for
n ∈ {1000, 1001, 5000, 5001, 20000, 20001} and 0≤m≤6, compares each with the main terms
above (asserting |error|/n < 0.08; the printed n=20001 errors are ≈10^(−3) or less) and
checks the sign (−1)^n of T_m, V_m for m≥2. Expected last line: `All 168 numerical
asymptotic and parity comparisons passed`; runtime 5–25 s.
