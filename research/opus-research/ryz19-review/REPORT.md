# Referee report on `ryz19/PROOF.md` (RYZ Questions 19 and 20)

*AI-generated referee report, 23 December 2026. Not peer reviewed.*

## Verdict

* **Theorem 2 / Lemma 2 (arithmetic): CORRECT.** Rederived in full; confirmed in exact arithmetic for l ≤ 600 and every claimed n ≤ 40.
* **Theorem 1 (analysis): CORRECT AS FAR AS I CAN DETERMINE; no gap found.** I rederived every displayed identity and every estimate used in Sections 2–7. Two one-line additions are needed (R1, R2 below); neither changes anything.
* **Consequence.** Questions 19 and 20 have a negative answer for n ≡ 0 (mod 3) and n ≡ 5, 8 (mod 9), every t > 0.
* **Limits.** This is one reader's check, not a formal verification. The part resting most on "bookkeeping by inspection" is the stability statement (St) in Section 3 (see "Weakest step"). An expert should still read that and Proposition 2 before the result is announced.
* **Numerics.** They support the theorem for small ε (residual falls to 10⁻¹⁶–10⁻¹⁸ with the truncation order). **The author's own illustration at n=3, ε=0.03 is poor evidence**: beyond degree about 35 its truncations stop converging properly. See step 9.
* **Priority.** No earlier answer found; one possibly relevant deleted record could not be read. See step 10.

## Repairs and additions (complete)

**R1 (Lemma 9, the Claim).** The direction ζ_y is a *fixed* vector δγ = ψ_yN\*+w_yγ\*′, whereas Lemma 7 uses displacement ψ_yN_τ along the path. At γ_τ the fixed vector has normal component ψ_y+τψ₁+O(τ²), so there is an extra term τC_hψ₁. Its degree-L coefficient is Z_L(h)[ψ₁]_L = 0 by (R1), so the Claim holds. The text says only "the rest is Lemma 7"; this sentence should be added. (Proposition 2 uses ψN with the current N and needs no change.)

**R2 (Lemma 2(ii)).** q depends on the truncation M. Say that one M ≥ max(j,4) is fixed when q(ρ_j) and q(D) are compared mod 9 (j ≡ 1 mod 3, j ≠ 1 gives j ≥ 4, so M ≥ j suffices). Also "q(ρ_j) ≠ 0 for all j ≥ 0" is only needed for j ≠ 1.

**Optional remarks.** (a) r = ½λ(λ−1)cot a and p = 0 in (1.1); giving the value would help readers. (b) "Not claimed" undersells one point: K_ε and −K_ε are different and A_{−K,ξ}(t) = A_{K,ξ}(−t), so the pair also answers negatively the *two-body* Barker–Larman uniqueness problem (Problem 1.1 of arXiv:2610.10229: equal volumes of all sections tangent to tB ⇒ K = L?) in these dimensions. The one-body problem (constant sections ⇒ ball) is untouched, as the author says.

## Weakest step

(St) and the "admissibility" paragraph of Section 3: uniform constants and strip losses are asserted for a finite chain of m operations, without listing the chain. I went through it: ℓ, S, n, q, θ′, τ_±, c_V, sin x/n₂, Y/sin u, e₀, the three powers in b, β_±, l_±, log v, e₁, κ, q̂, σ, Q, 𝔼, 𝔼^{-1}, 𝕃_±, 𝓡, 𝒜, 𝒜_q, V, H. Each is bounded linear with loss (Lemma 3), multilinear (Lemma 6), or a fixed analytic function of a quantity on the author's list, and κ needs only a mean, so no small divisor. The chain is finite and independent of ε, N and j. I find the statement true, but it is a sketch, and constants were not tracked numerically.

## Step-by-step record

**1. Source and reduction: correct.** Survey opened (title "Harmonic Analysis and Uniqueness Questions in Convex Geometry", p. 9). Verbatim, up to PDF line breaks:
> Question 19. Let K be convex body in Rⁿ containing the Euclidean ball of radius t > 0 in its interior. Suppose that A_{K,ξ}(t) = A_{K,ξ}(−t) for every ξ ∈ S^{n−1}. Is K origin symmetric?
>
> As one can check, the latter question is equivalent to the following question about slabs.
>
> Question 20. Let K be a convex body in Rⁿ containing the Euclidean ball of radius t > 0 in its interior. Suppose that vol_n(K ∩ {x : |⟨x,ξ⟩| ≤ t}) = max_{a∈R} vol_n(K ∩ {x : −t+a ≤ ⟨x,ξ⟩ ≤ t+a}) for all ξ ∈ S^{n−1}. Does this imply that K is origin symmetric?

v′(s) = A(t+s) − A(−t+s), and v^{1/n} is concave, so v is maximal at 0 iff v′(0) = 0: equivalence holds. Failure of symmetry about *any* point is stronger than needed. Scaling K by t/h moves the height h to t.

**2. Theorem 2: correct.** Rechecked: 2(r−j)(r+j+λ) = σ_r−σ_j and 2(r−j)(r+j+λ+1) = ρ_r−ρ_j; valuations s₃(2i)/2 and (s₃(2i+1)−1)/2; c₁ = 1/D, c₂ = 3/(10D²), c₃ = 3/(70D³), c₄ = 1/(280D⁴); ρ_j−D = (j−1)(2j+D); ρ₄−D = 3(10+n); −140D³q(D) = 91D²−34D−24, which mod 9 is 6, 3, 0 for D ≡ 1, 7, 4. So n ≡ 8 and 5 work and n ≡ 2 (mod 9) is genuinely not covered.
*Even l are needed*: E has only the modes 0, 2i, 2j, so every other even coefficient of 𝒜 must be inverted (row l of Lemma 9, and d\*_k ≠ 0 for small k in Lemma 10).
*(R3)*: cos 2a = (4−n)/(n+2) lies in {0, ±½, ±1} only for n = 4, 2, 10 (and n = 1); none is claimed.
`ref_arith.py` (own integer recurrence, exact rationals, l ≤ 600): every claimed n ≤ 40 has the single zero l = 3. The remark on n = 13 is right (zeros 3 and 9).

**3. Lemma 1: correct.** Stewart's Theorem 2 reads: Λ ≠ 0 ⇒ |Λ| > exp(−(16nd)^{2n+4} log A₁…log A_n log B), principal logarithms, integer b_i, B = max(|b_i|, e). With α = e^{2ia} (algebraic since h is a zero of a rational polynomial) and −1, Λ = m·2ia − 2j·iπ = 2i(ma−jπ), nonzero by (R3); |sin ma| ≥ (2/π)|ma−jπ|. The original 1993 paper was not opened.

**4. Linearisation at the ball: correct.** Derivative of the section volume in direction Z_l is |S^{n−3}|(1−h²)^{(n−3)/2}∫₀^π sin^{n−3} · Z_l(h) Z_l(cos θ). `ref_multiplier.py`, n = 3, 4, 5 at two heights, l ≤ 12: agreement ≤ 4·10⁻¹⁴ with the implicit derivative and ≤ 5·10⁻⁸ with finite differences.

**5. Sections 2–4: correct.** By hand:
- *Lemma 3*: division coefficients and the monotonicity of |k−m′|+|m′| on each side of min(0,k).
- *Lemma 4*: density |S^{n−3}| |n₂|^{−(n−3)} S Y D₀^{(n−4)/2}, D₀ = −p(x,u)p(x,−u); divergence formula in (b); homogeneity in (c); all parities.
- *Lemma 5*: both formulas, including the cancellation leaving c_V(T_a−T_{−a})w.
- *Lemma 6*: composition including the missing indices i < λ (they satisfy |i−k| ≥ ck); D^{−λ}AD^λ has first symbol α₁+iλα₀′; recursion E_{p+1} = 2GE_p−E_{p−1}+F_p with both symbols of F_p zero, which gives polynomial growth in p.
- *Proposition 1*: Ã_q has first symbol zero. The zeroth symbols cancel by (3.2) and the first by σ (upper sign) and (3.3) (lower sign). (3.4) is exactly the mean condition. 𝓡 is genuinely a k^{−2} *column* factor, which is what Lemma 10 needs.
- *Lemma 7*: correct. The product of two degree-L harmonics has no component of degree 2i > 2L, and the constant mode gives −hZ_L′(h).
- *Lemma 8*: correct. (⟨ψ_y⟩, Dκ, y₀) is an isomorphism because Σ_j/μ_j is unbounded in j; n = 4 is excluded by (R1) with (R3).

Numerics with own code:
- `ref_reduction.py` (generic non-symmetric meridian, n = 3, 5, true kernel by quadrature): k²|𝓡_{·k}|/η stays bounded for l = 5…320 (about 12–28 for n = 3, 38–68 for n = 5) and is stable for η = 0.02, 0.01, 0.005, i.e. 𝓡 = O(ηk^{−2}). Controls: dropping q̂ gives growth proportional to k; replacing κ by r makes the n = 3 value grow (13.8 at l = 20 to 53.8 at l = 320), with a much weaker effect for n = 5.
- `ref_kappa.py`: Lemma 8's formula agrees to 4–6 digits for n = 3, 5, 6, 9 and m = 2, 4, 8 at a non-resonant angle.
- `ref_lemma7.txt`: critical coefficient −2.323790 (n=3), −0.981981 (n=5), −0.734847 (n=6), equal to −hZ₃′(h); modes 8, 10, 12 give 0 to 6 digits; modes 2, 4, 6 do not, so 2i > 2L is really used.

**6. Lemmas 9 and 10: correct.**
- *Lemma 9*: at each order y meets three conditions (mean of H, κ, solvability at the next order), triangular and invertible. The case j = 0, quadratic in z₁, is handled by the symmetry s and gives y′₀ = 0. R1 applies here.
- *Lemma 10*: for bad k, i.e. |cos φ_k| < C₁/k, automatically |sin φ_k| ≥ ½ once k is large, so a small sin φ_k never occurs together with a small cos φ_k. The excluded b₀-interval has length ≤ 4M/k. Bad k have gaps ≥ ck^{1/τ}, so Σ1/k over bad k converges. k₀ depends on M only, and the finitely many smaller k use (R2).
- *Order of constants*: C₀ (from sup over b₀ of ‖z₁‖) → M = 8C₀ → k₀ → ε → b₀(ε). Not circular.
- *Is b₀ fixed once?* Yes. a is fixed by the parametrisation (all chords join x±a). The operator inverted at every iterate is 𝒟(κ\*) with the *same* d_k; the difference κ(γ)−κ\* is a component of F(z) and goes into the quadratic error. No "factor 2" comparison of divisors is needed.

**7. Proposition 2 and Section 7: correct.**
- |𝓡̃_⊥𝒟_⊥^{−1}| ≤ 2C₀ε/(2Mε) = 1/8 with no loss of strip; 𝒟_⊥^{−1} costs ε^{−1}δ^{−2}.
- The 4×4 matrix: the point that could fail is (6.1), since ε/|d_k| is only bounded by k²/(2M). It works because the bound is used on a fixed smaller strip and ε/|d_k| → 0 for each fixed k ≠ k_L (dominated convergence, uniform in b₀). Row k_L divided by ε needs only ψ → ψ⁰ without a rate, because [C_hψ]_L = 0 *exactly*. The limit matrix is invertible, so ‖𝓜^{−1}‖ ≤ C/ε.
- The error of η(z) is a sum of terms with factor k, H′ or V′, hence ≤ C‖F(z)‖‖g‖ with losses.
- Exponents: η_{j+1} ≤ η_j² follows from ε_{j+1} ≤ Kε^{−P}2^{Pj}ε_j². η₀ ≤ C_N ε^{N+1−P} with N ≥ 3P+10 gives η₀ ≤ ε^{2P+8} for small ε. P comes from Proposition 2 and (St), neither of which involves N. (K may depend on N harmlessly.)
- Strips: Σ4mδ_j ≤ ¼ for small δ_\*; the 4mδ_j step leaves room for (St) at R_{j+1}. Admissibility and the 2C₀ε bound change by a total ≤ ε². The limit satisfies F = 0 exactly and is real.

**8. Conclusion: correct.** V = H = 0 gives A_{K,ν_θ}(h) = m₀E(θ) for every θ, since θ(x) is a circle homeomorphism. Rotation about the axis takes any ξ to some ν_θ, and E(θ+π) = E(θ). Convexity and hB ⊂ int K follow from C²-closeness. Asymmetry: a centre of symmetry is the centroid, hence on the axis and O(ε) from 0; translation changes the radial function by −p₁ξ₁+O(ε²), which cannot cancel εZ_L for L ≥ 3.

**9. Independent numerics.** Own section code (polar coordinates in the cutting plane), residual evaluated on a different quadrature grid and off the collocation nodes.
- `ref_newton_ld.py` (80-bit, n = 3): max|A(h)−A(−h)| for ε = 0.01: 7·10⁻⁹, 7·10⁻¹¹, 7·10⁻¹³, 4·10⁻¹⁵, 5·10⁻¹⁷, 5·10⁻¹⁸ at truncation 9, 15, 21, 27, 33, 39. For ε = 0.02 it falls steadily from 9·10⁻⁹ (17) to 2·10⁻¹⁶ (65). No plateau, so no sign of an obstruction.
- `ref_newton.py`, n = 5: residual at rounding level (about 10⁻¹⁵) by truncation 25–49 for ε = 0.01 and by 49 for ε = 0.03.
- max|odd part of R|/ε lies between 0.998 and 1.006 in all runs with ε ≤ 0.03: the asymmetry is of order ε.
- `ref_lemma7.txt`, part (b): the author's form of the problem (A = c+s₁Z₈+s₂Z₁₀, all other modes even and odd solved for) also converges, to between 10⁻⁷ and 10⁻¹² at truncation 45.
- **Caveat, n = 3, ε = 0.03 (the author's example).** The residual stalls at 2·10⁻¹⁰ between truncation 49 and 69, and coefficients of degree 37–69 sit at about 10⁻⁹ instead of decaying. With least squares it is 2·10⁻¹¹ and still falls slowly (`ref_newton2.txt`). Coefficient growth in ε suggests that this branch loses analyticity near ε ≈ 0.04 (rough extrapolation). At ε = 0.1 the iteration fails for both n: residual 10⁻³ or worse and non-convex for n = 3; stuck near 10⁻⁵–10⁻⁶ for n = 5. This does not conflict with a theorem for *small* ε, but the author's truncated body (degree 27, residual < 10⁻⁹) should not be offered as evidence that an exact body exists at ε = 0.03, n = 3. I recommend replacing it by ε = 0.01.

**10. Priority.** arXiv API (Yaskin, Ryabogin, Myroshnychenko; Barker–Larman; sections at a distance), OpenAlex searches, OpenAlex list of works citing the survey (5 items, none relevant by title), web searches including one limited to hexagonmath.org and zenodo.org.
- No answer to Question 19 found. arXiv:2610.10229 (Fish, Ryabogin, Sun, Yaskin, 7 Oct 2026) still states the more general two-body problem for one t as open.
- Barker–Larman counterexamples (arXiv:2612.32525, n = 4; a Hexagon preprint for n = 3, seen only in a search summary) are origin symmetric, so they do not answer Question 19.
- Not resolved: a deleted Zenodo record, 10.5281/zenodo.24800429, "A simple three-dimensional counterexample to the section-distance question" (removed 18 Dec 2026 as spam). Content unknown; the title may refer to another problem.

## Not checked
- (St) with explicit constants; no value of P, m, δ_\* or an admissible ε was computed.
- The full author's system with a and κ both prescribed was not solved numerically; its parts (Proposition 1, Dκ, critical coefficient, the 3-mode E) were tested separately.
- The original Baker–Wüstholz paper; DLMF 18.18.22 (known result, not reopened); the Hexagon preprint 2610.00629, so the credit statement is unverified; zbMATH; Makai–Martini–Ódor.
- The author's scripts were read only through their outputs and were not rerun.

## Scripts
Run with a Python that has numpy and scipy; output is in the `.txt` file of the same name.
`ref_arith.py`, `ref_multiplier.py`, `ref_kappa.py`, `ref_reduction.py`, `ref_lemma7.py`, `ref_newton.py`, `ref_newton2.py`, `ref_newton_ld.py`; shared code in `ref_section.py`. All except `ref_arith.py` are floating point and are not part of any proof.
