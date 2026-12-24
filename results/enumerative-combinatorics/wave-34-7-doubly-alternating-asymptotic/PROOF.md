> **ID:** `Wave 34.7` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2025
> **Target / Source:** [MathOverflow 486548](https://mathoverflow.net/q/486548)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/doubly_alternating.py`](checks/doubly_alternating.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-34-7.md)

---

# The asymptotic for doubly alternating permutations

**Scope.** [Stanley MO486548](https://mathoverflow.net/questions/486548/descent-sets-and-inverse-descent-sets-of-a-permutation)
asks in Addenda 2 and 3 for the asymptotic of g_n, the number of
permutations for which both the permutation and its inverse are
alternating (the same fixed alternating convention). This answers
that separate published question, not the main distinct-pair
enumeration or Gessel's maximum-multiplicity conjecture. The exact
ordinary series is Stanley's prior result (also (2.2) of
[Two-sided permutation statistics via symmetric functions](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/twosided-permutation-statistics-via-symmetric-functions/1602209EF9ECEA0A9AB107A6F4079BCE)).

Put λ=4/π² and δ_n=1 for even n, zero for odd n. Then

```math
g_n=\frac{16}{\pi^2} n!\lambda^n
\left[1+\frac{\lambda^{-2}}{3n}
+\frac{\lambda^{-2}(\delta_n/2-1/3)+\lambda^{-4}/18}{n^2}
+O(n^{-3})\right].
```

The same argument gives the expansion to every fixed order
in 1/n, separately for the two parities.

Let E_m be the Euler numbers and p_m=E_m^2/m!.
Write U(y)=sum_{r≥0} y^r/(2r+1), so arctanh x=x U(x²).
Stanley's series gives exactly

```math
g_n=\sum_{j=0}^{\lfloor n/2\rfloor}p_{n-2j}
[y^j]\, U(y)^{\,n-2j}(1-y)^{-\delta_n/2}.
```

There are absolute constants c,C>0 such that
c m!λ^m ≤ p_m ≤ C m!λ^m for every m. Indeed sec x+tan x has its
nearest pole at π/2, with principal part 2/(π/2−x);
the potential pole at −π/2 is removable. Subtract the principal part
and apply the Cauchy bound on a circle of radius strictly between π/2
and the modulus of the next pole. Thus
$`p_m=(16/\pi^2)m!\lambda^m(1+O(\theta^m))`$
for some θ<1; adjust constants for finitely many m.

The key is a uniform bound even when j is large. Coefficientwise,
U(y) and (1−y)^{-δ_n/2} are majorized by (1−y)^{-1}. If m=n−2j,
the ratio of the j-term to p_n is at most

```math
C'\lambda^{-2j}\frac{m!}{n!}\binom{m+j}{j}
=C'\frac{\lambda^{-2j}}{j!}\frac{(n-j)!}{n!}
\le C'\frac{(2\lambda^{-2}/n)^j}{j!},
```

using j≤n/2. The sum of the terms j≥J is therefore O_J(p_n n^{-J})
for each fixed J. This proves the requested leading term without
assuming that finitely many dominant-looking coefficients exhaust it.

The j=0 coefficient is one. The j=1 coefficient is
(n−2)/3+δ_n/2 and the j=2 coefficient is n²/18+O(n),
since its quadratic contribution comes from taking y in two
different U factors. For these fixed j use the Euler asymptotic and
expand factorial ratios. They give the displayed correction terms;
j≥3 contributes the stated error. For any fixed j the coefficient
is a polynomial in n separately for even and odd n, by truncating
U to degree j and expanding its power. The same tail bound
justifies all fixed orders of expansion.

## Prior work and what is new

- The exact generating function is Stanley's: R. P. Stanley, *Alternating permutations and
  symmetric functions*, J. Combin. Theory Ser. A 114 (2007), Theorem 3.1
  ([arXiv:math/0603520](https://arxiv.org/abs/math/0603520)); it is restated as (2.2) in
  Gessel–Zhuang ([arXiv:2306.15785](https://arxiv.org/abs/2306.15785)). The sequence is
  OEIS [A007999](https://oeis.org/A007999).
- The leading behaviour g_n ~ E_n²/n! was conjectured by Stanley in Addendum 3 of the
  MathOverflow question ("these remaining terms seem asymptotically negligible ... this needs
  to be proved"). The asymptotic of the Euler numbers from the poles of sec x + tan x is
  classical (see Stanley's survey [arXiv:0912.4240](https://arxiv.org/abs/0912.4240), (1.10),
  and Flajolet–Sedgewick, *Analytic Combinatorics*, Example IV.35).
- New here: the uniform tail bound that proves Stanley's conjectured leading term, and the two
  explicit correction terms (parity-dependent at order n^-2). No earlier proof of the leading
  term or of the corrections was found (search December 2026; see the review report). The
  main question of the thread (the growth rate L of the number of descent-set pairs) is not
  addressed here; a MathOverflow answer of October 2026 states L = 4.

## Reproducibility

`python3 checks/doubly_alternating.py` (standard library only, under one second) compares the
exact formula above with brute-force counts for n ≤ 8 and prints, for n = 30, 31, 60, 61, 100,
101, the ratio g_n/p_n, the three-term prediction and n³ times their difference (bounded,
about 10 for even and 0.6 for odd n). The proof does not depend on this computation; it is a
sanity check.
