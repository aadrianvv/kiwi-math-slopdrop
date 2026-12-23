# Hayman–Lingham Problem 7.54 (Rippon): STATUS

*AI-generated research draft. Not peer reviewed.* Proofs are in PROOF.md.

## Exact source text

[arXiv:1809.07200, Problem 7.54](https://arxiv.org/pdf/1809.07200#page=178) (PDF p. 178, printed p. 177), complete:

> **Problem 7.54** Let φ_t(z) = e^{tz} − 1, φ_t¹ = φ_t and φ_t^{n+1} = φ_t ∘ φ_tⁿ for n ≥ 1; it follows that
> φ_t¹(−1) = e^{−t} − 1 = −t + t²/2! − …,
> φ_t²(−1) = e^{t(e^{−t}−1)} − 1 = −t² + … etc.
> Are the coefficients in these formal power series for {φ_tⁿ(−1)}_{n=1}^∞ uniformly bounded by 1 in modulus?
> (P. J. Rippon)
>
> **Update 7.54** No progress on this problem has been reported to us.

The iterated function is φ_t, the superscript is the n-th iterate, the evaluation point is −1 (the omitted value of φ_t), and the series is in t. The coefficient of tⁿ in φ_tⁿ(−1) is exactly −1, so "bounded by 1" has to allow equality.

Context: with a = te^{−t} and T(w) = e^{aw}, Tⁿ(0) = e^t(1 + φ_tⁿ(−1)). This is the infinite exponential of Baker–Rippon 1983. That paper proves convergence for |t| < 1 and for t a root of unity, and divergence for almost all |t| = 1. A text search of it and of Baker–Rippon 1984 found nothing about the coefficients of the φ_tⁿ(−1).

## Verdict: PARTIAL

| Question | Answer |
|---|---|
| (ii) Uniformly bounded by some constant | **Yes**, constant 10.82, all n, all degrees (Theorem 1) |
| (i) Bounded by 1, n ≤ @N@, all degrees | **Yes**, computer-assisted; equality only at tⁿ (Theorem 2) |
| (i) Bounded by 1, every n, degrees k ≤ 2n | **Yes**, small computation; equality only at tⁿ (Theorem 4) |
| (i) Bounded by 1, n > @N@ and k > 2n | **Open** |

No counterexample was found, and the numerics strongly suggest that the answer is yes.

## Numerical picture (floating point unless stated)

- Exact rational table, n ≤ 40, degree ≤ 150: the largest modulus apart from tⁿ is 0.594420 (n = 6, t¹³).
- For n = 2000 the coefficients come in blocks jn ≤ k < (j+1)n with energies 1.470, 0.362, 0.156, 0.087, 0.055, …; the largest coefficient of block j is about −1/j, at k = jn + j − 1.
- (1/2π)∫|x_n|² over |t| = 1 is about 2.40 for large n; a bound of about 2.47 (the energy of block 1 plus 1) valid for all n would finish the problem, by Proposition 3(c) and Theorem 4.
- max |x_n| on |t| = 1 grows slowly (7.7 at n = 200), so Cauchy's estimate on the unit circle fails.
- The winding number of x_n(e^{iθ}) about w never exceeded n (n ≤ 25 with 400 random points w each; n ≤ 20 on five circles). So x_n looks n-valent in |t| < 1. Not proved.

## What is missing, and routes that do not work as they stand

1. **Sharp L² bound.** The recursion of Theorem 1 cannot give the constant 1. It bounds 4·mean (Re t x_n)⁺, whose true value is about 1.56. The best constant its one-step version can give is about 8.75 (numerical solution of the obstacle problem).
2. **No contraction.** Errors do not contract under x_{n+1} → x_n = t^{−1} log(1 + x_{n+1}), because the dynamics on |t| = 1 is neutral (mean of log|1 + x_{n+1}| is 0). Feeding better approximations into the recursion does not improve it.
3. **Univalence alone is too weak.** For |t| < 1, x_n(t) = ψ_t(tⁿw₀(t)) with ψ_t univalent, but Koebe-type extremal constants are far above 1.
4. **Blocks.** The method of Theorem 4 (Fekete-type bound at orbit points plus exact zero means) controls h = −lim x_n/tⁿ in L². It should extend to k ≤ Kn for fixed K, since block j is governed by h^j times an explicit rational function of t. Not carried out.
5. **The tail k/n → ∞, uniformly in n,** is the real gap. If x_n were n-valent in |t| < 1 (item above), area estimates should give |a_{n,k}| → 0 as k/n → ∞ with explicit rates, leaving finitely many blocks for item 4. This is a plan, not a proof.
6. x_n is not n-valently starlike: Re(t x_n′/x_n) becomes negative on |t| = 1 for larger n (seen at n = 15).

## Literature search

- Searched: arXiv API, OpenAlex, zbMATH Open (Rippon, exponential), Zenodo, general web search, and web search restricted to hexagonmath.org and zenodo.org (its /search page was not queried). Nothing on Problem 7.54 or on these coefficients.
- Read: Problem 7.54 in arXiv:1809.07200; introduction of Baker–Rippon 1983. Text-searched only: the rest of that paper and Baker–Rippon 1984.
- Not reached: the full text of Rippon, *Infinite exponentials*, Math. Gazette; Baker–Rippon, *A note on infinite exponentials*, Fibonacci Quart. 1985 (seen only as a search result); the original conference problem list in which 7.54 first appeared; a systematic list of works citing arXiv:1809.07200.

## Files

- PROOF.md: statements and proofs.
- verify.cpp: Theorem 2. omega.cpp: Theorem 4. table.py: exact rational cross-check. Commands are in PROOF.md.
