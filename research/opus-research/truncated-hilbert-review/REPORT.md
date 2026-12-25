# Referee report: `truncated-hilbert-bv/PROOF.md`

*AI-generated review of an AI-generated draft. Neither has been peer reviewed. 25 December 2026.*

## Verdict: correct

The Theorem, its proof (Steps 1–5) and Corollary 1 are correct. The conjecture of Alaifari, Pierce and Steinerberger is false, in both
forms in which they state it, for every pair I, J they consider. I rederived every step and found no gap. No repair is needed.
Corollaries 2 and 3 are also correct. Corollary 2 relies on the authors' Theorem 2.4, whose published proof I read but did not
fully verify; Corollary 3's lower bound on the diameter does not rely on it. There are three small inaccuracies outside the proof,
listed at the end. I found no earlier proof or disproof, but the search has holes, also listed.

## The numbered points

**1. Step 1 (measure, Bernstein, signs): correct.** The Bernstein inequality used is the pointwise one, |R'(x)| ≤ n(1−x²)^{−1/2} max_{[−1,1]}|R|
for deg R ≤ n, at x = 0. It gives the constant n = m+1. Markov's n² would only matter at the endpoints. So |ν| ≤ n and ψ has
variation at most n, *not* √n. The √(m+1) in the final bound comes from Step 2, which averages h = √n copies of ψ over a window of
length t = 1/n: h·t·n = h. The coordinator's summary, "corrected by a function of total variation at most √(m+1)", describes q, not ψ,
and is right.
Signs: ψ(x) = −ν((−∞,x]) gives dψ = −dν. ψ = 0 to the left of −1, and for x ≥ 1 because ν(1) = 0 (take R = 1). Hence
∫ψR' = −∫R dψ = ∫R dν = R'(0) = P(0), with deg R ≤ m+1 = n as required.
The quoted Riesz formula is right too: apply Riesz's formula at θ = 0 to T(θ) = R(−sin θ), whose derivative at 0 is −R'(0). I also built a
different ν (Lagrange interpolation at Chebyshev extreme points), with mass n for n odd and n−1 for n even.

**2. Step 2: correct.** For q of compact support, q(x) is the increment from −∞ to x and also minus the increment from x to +∞. So
2|q(x)| ≤ |q|_TV ≤ h. On [0,t) this gives f = h − q ≥ h/2, so ‖f‖₂² ≥ (h²/4)t = 1/4. Orthogonality: ∫ψ(x−s)P(x)dx = P(s), and
integrating in s over [0,t) gives ∫qP = ∫bP. |f|_TV ≤ 2h + h, so the ratio is at most 6√(m+1).

**3. Step 5 (placement): correct for every pair of finite open intervals with I ⊄ J**, I non-empty. I \ cl(J) is open. If it were empty, I would lie in the
interior of cl(J), which is J. So a ball of radius 4ρ about some x₀ fits in I \ cl(J). The support of F_m lies within 2ρ of x₀ and J lies outside
distance 4ρ, so the distance from J to the support is at least 2ρ and the kernel is never singular. This includes overlapping intervals, touching
intervals, and J ⊂ I. The last is the interior problem, for which the paper makes no conjecture.

**4. The source: quoted accurately.** I read the arXiv v4 source and the published PDF.
- Cases: 1 is I ⊂ J, 2 is J ⊂ I, 3 is disjoint, 4 is overlapping with neither containing the other. The conjecture follows Theorem 2.1, which is for
  Cases 3 and 4. All of these have I ⊄ J, so the Theorem covers them.
- Forms: "We conjecture h(κ) ≥ c₁e^{−c₂κ} for constants c₁, c₂ > 0 depending only on I and J", for f ∈ BV(I); (2.1) for weakly differentiable
  f, with ‖f_x‖_{L¹(I)}; and in the abstract ‖f_x‖_{L²} replaced by ‖f_x‖_{L¹}. The published version has all three.
- Variation on I or on ℝ: the paper uses ∫_I|f_x|, that is, variation on I, without endpoint jumps. For F_m ∈ C_c^∞(I) the two agree, so the
  counterexample works under either reading and in every class considered (BV, W^{1,1}, H¹, C_c^∞).
- Consistency with Theorem 2.4: that theorem needs 2^{−m} ≥ c₁exp(−c₂κ_m²), i.e. κ_m ≥ c√m, which is compatible with (1). To test it with actual
  constants I computed the inputs of its proof for I = (0,1), J = (2,3) (`svd_check.py`, floating point, n ≤ 14): −ln σ_n ≈ 4.1n and
  max_x|∫₀ˣu_n| ≈ 0.51 to 0.57 divided by n. If these persist for all n, the authors' argument allows a ratio as small as about exp(−2.7κ²).
  For the same pair the counterexample has −ln(ratio) ≤ 0.07κ² for every m tested. There is no conflict.
- Consistency with Theorem 2.2 (‖f_x‖_{L²}): a spike of height √m and width 1/m, smoothed at scale 1/m, has ‖f_x‖_{L²}/‖f‖_{L²} of order at least m,
  so the bound exp(−cm) is not violated.

**5. Scaling: correct.** With F(x) = g((x−x₀)/ρ), ‖F'‖₁ = ‖g'‖₁ and ‖F‖₂ = ρ^{1/2}‖g‖₂. So κ gains ρ^{−1/2}, and ρ depends only on I and J, not on m. Both sides of
(2) scale by ρ^{1/2}, so the factor 2^{−m} is unchanged. For p < 2 a bound c₁exp(−c₂κ^p) would give c₂C^p(m+1)^{p/2} + ln(1/c₁) ≥ m ln 2 for all m,
which is false. The order of quantifiers is right: c₁, c₂ depend only on I and J.
A slightly stronger form also holds and could be stated. For every κ ≥ 14ρ^{−1/2}, taking m+1 = ⌊ρκ²/49⌋ gives
inf{‖HF‖_{L²(J)}/‖F‖₂ : F ∈ C_c^∞(I), F ≠ 0, ratio ≤ κ} ≤ 4·exp(−(ρ ln 2/49)κ²), for all large κ and not only along the sequence κ_m.

**6. Tail estimate: correct.** The remainder is (x/y)^{m+1}/(y−x). For |x| ≤ 2 and |y| ≥ 4 we have |x/y| ≤ 1/2 and |y−x| ≥ |y|/2, so it is at most 2^{m+2}|y|^{−m−2}. ‖g‖₁ ≤ 4^{1/2}‖g‖₂
because the support has length at most 4. The integral in (6) is 2·4^{−2m−3}/(2m+3), and the product is
(√2/π)(2m+3)^{−1/2}2^{−m}. The bound is over all |y| ≥ 4, so it holds uniformly in J and even for unbounded J.

**7. Smoothing: correct.** An even mollifier maps polynomials of degree ≤ m to polynomials of degree ≤ m, so the moments stay exactly zero. Variation does not increase, and the L² norm converges.
The support stays in (−1−ε, 3/2+ε) ⊂ (−2,2). ε may depend on m, since nothing later uses its size. The function is non-zero because its norm is close to at least 1/2.

**8. Own computation.** `referee_check.py` uses a different ν, applies an explicit C_c^∞ bump of width 1/(20(m+1)), and treats seven pairs: two with a gap, two overlapping, one
touching, two with J ⊂ I. It uses 120 digits (floating point, a check and not a proof), for m = 1, 2, 3, 5, 9, 14, 20, 30. All assertions pass: moments below 10^{−90}, |q| ≤ h/2, |f|_TV ≤ 3h, κ ≤ 7ρ^{−1/2}√(m+1),
ratio ≤ 2^{−m}. In the table κ is computed with |f|_TV, which is at least the variation of the smoothed function. For the overlapping pair I = (0,3), J = (−1,1):

| m | κ ≤ | ‖HF‖_{L²(J)}/‖F‖₂ | −ln(ratio)/κ | −ln(ratio)/(ρκ²) |
|---|---|---|---|---|
| 5 | 16.8 | 4.5e−8 | 1.01 | 0.239 |
| 9 | 22.5 | 4.6e−12 | 1.16 | 0.206 |
| 14 | 29.5 | 8.3e−18 | 1.34 | 0.181 |
| 20 | 34.9 | 1.9e−23 | 1.50 | 0.172 |
| 30 | 42.4 | 9.8e−33 | 1.74 | 0.164 |

From m = 2 on, the fourth column grows, as the disproof requires, while the last one levels off.

## Corollaries

- **Corollary 1:** correct (point 5).
- **Corollary 2:** correct, given Theorem 2.4.
- **Corollary 3:** correct. 0 and the normalised F_m both lie in S, and 2^{−m} ≈ δ gives ‖F_m‖₂ of order |log δ|^{−1/2}. It is stated for exact data g = 0 only, and the text says so.

## Small inaccuracies (none affects the proof)

1. "It confirms … that |ν| = m+1" (section Checks) is wrong for odd m. The nodes −sin θ_k then coincide in pairs with opposite weights, and `check.py` adds the weights without merging them.
   The true mass is smaller: √2 for m = 1, 3.378 for m = 3, 7.367 for m = 7. The proof only uses |ν| ≤ m+1. Say "≤".
2. "All 18 works that OpenAlex lists": it lists 19 today. I do not know which one the author's count omitted.
3. Corollary 2 could use the stronger form in point 5, which covers all large κ.

## Literature

No earlier proof or disproof found. What I looked at:
- The 19 citing works in OpenAlex and the list in Semantic Scholar, by title. I text-searched the arXiv versions of 14 of them for "conjectur" and for the passages naming the authors:
  2612.27490, 2602.04844, 2104.00105, 2005.10120, 2003.06402, 2002.02073, 1903.11346, 1810.10128, 1804.05779, 1708.04285, 1705.02651, 1605.05511, 1605.03866, 1507.01141.
  Only 1605.05511 (dyadic Hilbert transform) mentions the conjecture, and it says its approach gives nothing towards it.
- Zenodo record 24433149 (November 2026), a collection of nine manuscripts that cites the paper: text-searched. It uses only Theorem 2.2.
- arXiv API searches: "truncated Hilbert transform", "finite Hilbert transform", Hilbert transform with total variation, interior problem or lower bounds, and by author. zbMATH Open, title
  "truncated Hilbert transform" (11 entries). One Crossref query. Five web searches, two of them aimed at Zenodo or hexagonmath.org.

Not reached: MathSciNet, Google Scholar, OpenAlex full-text search (temporarily closed to anonymous users), MathOverflow (blocked for the search tool), hexagonmath.org's own search (not attempted, robots.txt), the full text of
the citing works that have no arXiv version (two French theses, the 2021 book chapter, the 2026 CBCT paper).

## Not checked

- The proof of Theorem 2.4 in full. I read the main argument and tested its two inputs numerically for one pair of intervals, but did not verify the asymptotics of the singular functions in its appendix. Only Corollary 2 depends on it.
- The numerics are not interval arithmetic. The proof does not use them.

## Files

    python referee_check.py    # expected output: referee_check.out, ending "all assertions passed"; needs mpmath; under two minutes
    python svd_check.py        # expected output: svd_check.out; needs mpmath and numpy
