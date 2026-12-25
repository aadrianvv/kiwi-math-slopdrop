# The Alaifari–Pierce–Steinerberger conjecture on the truncated Hilbert transform is false

*AI-generated research draft. It has not been peer reviewed. 25 December 2026.*

**Verdict: DISPROVED**, with the exact order of the correct bound.

## The question

R. Alaifari, L. B. Pierce, S. Steinerberger, *Lower bounds for the truncated Hilbert transform*, Rev. Mat. Iberoam. 32 (2016),
23–56 ([arXiv:1311.6845v4](https://arxiv.org/abs/1311.6845), [doi:10.4171/rmi/880](https://doi.org/10.4171/rmi/880)).
Let I, J be non-empty finite open intervals, neither contained in the other (their Cases 3 and 4), f supported on I, and
Hf(y) = (1/π) p.v.∫ f(x)/(y−x) dx. Their Theorem 2.1 gives a positive function h, depending on I and J, with
‖Hf‖_{L²(J)} ≥ h(|f|_TV/‖f‖₂) ‖f‖₂ for f ∈ BV(I). They then write (p. 6 of the arXiv version):

> "We conjecture h(κ) ≥ c₁e^{−c₂κ} for constants c₁, c₂ > 0 depending only on I and J."

and, for weakly differentiable functions, inequality (2.1):

> ‖Hf‖_{L²(J)} ≥ c₁ exp(−c₂ ‖f_x‖_{L¹(I)}/‖f‖_{L²(I)}) ‖f‖_{L²(I)}.

The abstract states the same conjecture. The published version repeats it. Two of their results matter here:

- Theorem 2.2: (2.1) holds with ‖f_x‖_{L²} in place of ‖f_x‖_{L¹}, and that is sharp.
- Theorem 2.4: for f ∈ W^{1,1}(I), ‖Hf‖_{L²(J)} ≥ c₁ exp(−c₂ |f|²_TV/‖f‖₂²) ‖f‖₂.

## The result

**Theorem.** Let I, J be finite open intervals with I ⊄ J. There are ρ = ρ(I,J) > 0 and, for every integer m ≥ 1, a nonzero
real F_m ∈ C_c^∞(I) with

  (1) κ_m := ‖F_m'‖_{L¹}/‖F_m‖_{L²} ≤ 7 ρ^{−1/2} √(m+1), and
  (2) ‖HF_m‖_{L²(J)} ≤ 2^{−m} ‖F_m‖_{L²} ≤ 2 exp(−(ρ log 2/49) κ_m²) ‖F_m‖_{L²}.

**Corollary 1.** The conjecture is false for every admissible pair I, J, in both forms and even for C_c^∞ functions. More
generally exp(−c₂κ) cannot be replaced by exp(−c₂κ^p) for any p < 2.

*Proof.* The conjecture would give c₁ exp(−7c₂ρ^{−1/2}√(m+1)) ≤ 2^{−m} for all m, which fails for large m. The same
argument works for κ^p with p < 2. ∎

**Corollary 2.** The quadratic exponent in their Theorem 2.4 is optimal: the best function of κ in that theorem is squeezed between
exp(−Cκ²) and exp(−cκ²) along κ_m, and κ_m is comparable to √m.

*Proof.* The upper bound is (2). The lower bound is Theorem 2.4 (cited, not reproved here). Applied to F_m, it gives
c₁exp(−c₂κ_m²) ≤ 2^{−m}, so κ_m ≥ c√m for large m, while (1) gives the converse. ∎

**Corollary 3.** The reconstruction rate |log δ|^{−1/2} in their Corollary 2.1 is optimal. If κ₀ > 0 is fixed and
S = {f ∈ W^{1,1}(I) : ‖Hf‖_{L²(J)} ≤ δ, |f|_TV ≤ κ₀} (exact data g = 0), then diam S ≥ c|log δ|^{−1/2} for small δ.

*Proof.* Normalise ‖F_m‖₂ = κ₀ρ^{1/2}/(7√(m+1)). Then |F_m|_TV ≤ κ₀ and ‖HF_m‖_{L²(J)} ≤ C2^{−m}. Take m least with C2^{−m} ≤ δ. ∎

**Why the conjecture fails.** A function of total variation N and L² norm 1 may contain one spike of height about N and width about
N^{−2}. Its mass is only 1/N, so a correction of total variation about N makes it orthogonal to all polynomials of
degree up to about N². The Hilbert transform at a distance then sees only an exponentially small tail, of order exp(−cN²).

## Proof of the Theorem

**Step 1 (a compactly supported reproducing function).** Let n = m+1. Bernstein's inequality at the point 0 says
|R'(0)| ≤ n · max_{[−1,1]}|R| for real polynomials R of degree at most n. So R ↦ R'(0) is a functional of norm at most n on
these polynomials, as a subspace of C[−1,1]. By the Hahn–Banach and Riesz theorems there is a real measure ν on [−1,1] with

  (3) ∫ R dν = R'(0) for all real polynomials R of degree ≤ n, and |ν|([−1,1]) ≤ n.

(Explicitly, by M. Riesz's interpolation formula, ν = Σ_{k=1}^{2n} (−1)^k (4n sin²(θ_k/2))^{−1} δ_{−sin θ_k} with
θ_k = (2k−1)π/(2n).) Taking R = 1 shows that ν has total mass 0. Hence ψ(x) := −ν((−∞,x]) vanishes outside [−1,1], and its
total variation on the line is |ν| ≤ n. Let P be a polynomial of degree ≤ m and R a primitive of P. Then deg R ≤ n and, as
dψ = −dν and ψ has compact support,

  (4) ∫ ψP dx = ∫ ψR' dx = −∫ R dψ = ∫ R dν = R'(0) = P(0).

**Step 2 (the spike and its correction).** Put h = √n and t = 1/n = h^{−2}, so t ≤ 1/2. Define

  b = h·1_{[0,t)}, q(x) = h∫₀ᵗ ψ(x−s) ds, f = b − q.

The function f is supported in [−1, 3/2]. For deg P ≤ m, (4) applied to P(·+s) gives ∫ψ(x−s)P(x)dx = P(s). So
∫qP = h∫₀ᵗP(s)ds = ∫bP, that is

  (5) ∫ f P dx = 0 for every polynomial P of degree ≤ m.

*Total variation.* |b|_TV = 2h, and |q|_TV ≤ h·t·n = h. So |f|_TV ≤ 3h.

*Norm.* A function with compact support is bounded by half its total variation, so |q| ≤ h/2. On [0,t) we have b = h, hence f ≥ h/2.
So ‖f‖₂ ≥ (h/2)t^{1/2} = 1/2.

Therefore |f|_TV/‖f‖₂ ≤ 6√(m+1).

**Step 3 (smoothing).** Let φ_ε be a standard even mollifier supported in (−ε,ε), and f_ε = f∗φ_ε ∈ C_c^∞. For small ε its support
is in (−2,2). Its total variation is at most |f|_TV. As ε → 0, f_ε → f in L². And (5) persists, because
∫(f∗φ_ε)P = ∫ f (φ_ε∗P) and φ_ε∗P is a polynomial of degree ≤ m. Fix ε = ε(m) so small that ‖f_ε'‖₁/‖f_ε‖₂ ≤ 7√(m+1), and
write g = f_ε.

**Step 4 (the Hilbert transform away from the support).** Let |y| ≥ 4 and |x| ≤ 2. Then

  1/(y−x) = Σ_{k=0}^{m} x^k/y^{k+1} + (x/y)^{m+1}/(y−x), and |(x/y)^{m+1}/(y−x)| ≤ 2^{m+2}|y|^{−m−2},

because |y−x| ≥ |y|/2. By (5) the finite sum contributes nothing to Hg(y). Since ‖g‖₁ ≤ 2‖g‖₂ (the support has length at most 4),

  |Hg(y)| ≤ (1/π) 2^{m+3} |y|^{−m−2} ‖g‖₂ for |y| ≥ 4.

Squaring and integrating, ∫_{|y|≥4} y^{−2m−4} dy = 2·4^{−2m−3}/(2m+3). Hence

  (6) ‖Hg‖_{L²(|y|≥4)} ≤ (1/π) 2^{m+3} · √2 · 2^{−2m−3} (2m+3)^{−1/2} ‖g‖₂ = (√2/π)(2m+3)^{−1/2} 2^{−m} ‖g‖₂ ≤ 2^{−m}‖g‖₂.

**Step 5 (placing it in I).** The open set I \ closure(J) is non-empty. Otherwise the open interval I would lie in the interior of
closure(J), which is J, contrary to hypothesis. So there are x₀ and ρ > 0 with [x₀−2ρ, x₀+2ρ] ⊂ I and
(x₀−4ρ, x₀+4ρ) ∩ J = ∅. They depend only on I and J. Put F_m(x) = g((x−x₀)/ρ). Then F_m ∈ C_c^∞(I), ‖F_m'‖₁ = ‖g'‖₁, and
‖F_m‖₂ = ρ^{1/2}‖g‖₂, which gives (1). Also HF_m(y) = (Hg)((y−x₀)/ρ), and y ∈ J implies |y−x₀|/ρ ≥ 4. So (6) gives the first
inequality of (2). By (1), m ≥ ρκ_m²/49 − 1, so 2^{−m} ≤ 2·exp(−(ρ log 2/49)κ_m²). This is the second inequality. ∎

(In Case 4, where I and J overlap, nothing changes: J is at distance at least 2ρ from the support of F_m, so no principal
value is involved.)

## What is not claimed

- Nothing is said against Theorem 2.2 of the paper, where ‖f_x‖_{L²} appears. For the functions here ‖F_m'‖_{L²} is much larger
  than ‖F_m'‖_{L¹}.
- The lower bound exp(−Cκ²) is their Theorem 2.4. It is cited, not reproved.
- The constants 7, 49 and 2 are not optimised.

## Checks

`check.py` builds f from the explicit measure ν, for m = 1, 2, 4, 8, 12, 16, 24, in 100-digit arithmetic. It confirms that the
moments up to order m vanish, that |ν| = m+1, that |f|_TV ≤ 3√(m+1), that ‖f‖₂ ≥ 1/2, and that the ratio on J = (4,5) is at
most 2^{−m}. It is a sanity check and not part of the proof. Run with any Python that has mpmath:

    python check.py      # about ten lines of output, ending with "all assertions passed"

## Literature search (25 December 2026)

- All 18 works that OpenAlex lists as citing the paper, by title. None announces a result on the conjecture. The closest,
  A. Rüland, *Quantitative invertibility and approximation for the truncated Hilbert and Riesz transforms*
  ([arXiv:1708.04285](https://arxiv.org/abs/1708.04285)), was searched by text: it mentions neither the conjecture nor bounded variation.
- *Lower bounds for the dyadic Hilbert transform* ([arXiv:1605.05511](https://arxiv.org/abs/1605.05511)) restates the conjecture and says that
  its approach gives nothing towards it. Lederman–Steinerberger ([arXiv:1605.03866](https://arxiv.org/abs/1605.03866)) was searched by text;
  it does not treat it.
- arXiv abstract searches for "truncated Hilbert transform" and for the authors; OpenAlex title searches; three web searches, one
  aimed at Zenodo and hexagonmath.org. No proof or disproof was found.
- Not reached: Steinerberger's online list of open problems (removed from his page), Zenodo's own search, MathSciNet.

## Remarks added after the review

An independent AI referee rederived every step and found **no gap; no repair is needed**
([report](../truncated-hilbert-review/REPORT.md)). This is not human peer review. The corrections below have not
been carried out in the text above.

1. **A false side remark.** "|ν| = m+1" in the Checks section is false for odd m (atoms coincide and partly cancel;
   the total mass is √2 for m = 1). It should read "≤ m+1", which is all the proof uses.
2. **Confirmed.** Pointwise Bernstein at 0 gives |ν| ≤ m+1, so ψ has variation ≤ m+1; the √(m+1) belongs to q, from
   averaging over a window of length 1/(m+1). |q| ≤ |q|_TV/2 gives ‖f‖₂ ≥ 1/2 and a ratio ≤ 6√(m+1). I ∖ cl(J) is
   open and non-empty whenever I ⊄ J, and the support stays at distance ≥ 2ρ from J, also for overlapping or
   touching intervals and for J ⊂ I. Scaling, the case p < 2, the tail estimate (uniform for |y| ≥ 4 in scaled
   coordinates) and the smoothing (the moments stay exactly zero) are correct. The bound holds for all large κ, not
   only along κ_m.
3. **Source.** The referee read arXiv v4 and the published PDF: the quotations are accurate; the conjecture covers
   disjoint and overlapping pairs, neither interval containing the other; variation is taken on I, which makes no
   difference for functions in C_c^∞(I); there is no conflict with Theorems 2.2 or 2.4 of the source.
4. **Corollary 2** depends on the authors' Theorem 2.4; its main argument was read and its two inputs tested
   numerically for one pair, but the appendix asymptotics were not verified.
5. **Numerics by the referee** (floating point at 120 digits, not interval arithmetic): a different measure ν, an
   explicit C_c^∞ bump, seven interval pairs (two overlapping), m up to 30; all assertions pass. For I = (0,3),
   J = (−1,1), m = 30: κ ≤ 42.4 and ratio 9.8·10⁻³³. The coordinating session reran this script.
6. **Literature.** No earlier proof or disproof found (OpenAlex and Semantic Scholar citation lists, the text of 14
   citing arXiv papers, arXiv, zbMATH, Crossref, the web). OpenAlex lists 19 citing works, not 18. Not reached:
   MathSciNet, Google Scholar, MathOverflow, four citing works without arXiv versions.
