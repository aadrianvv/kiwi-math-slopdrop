# Referee report on research/opus-research/nsw7/PROOF.md

**Verdict: CORRECT, with small textual repairs (R1-R3 below); no gap found in the mathematics.**
I rederived every step by hand and tested it with independent code, looking for an error. The proof establishes convexity
of q_δ for every centrally symmetric s-concave probability on ℝ^d with full-dimensional support, all s ∈ [−∞,1] and all
δ ∈ (0,1/2]. That is an affirmative answer to Problem 7 of Nagy–Schütt–Werner. I found no earlier answer in the literature
I could reach. **Bobkov's 2010 paper could not be opened**, so its content is known only through the survey.

AI-generated referee report; not peer reviewed. A specialist should still read Steps 4–5 before this is announced.

## Repairs (none affects the argument)

- **R1 (δ = 1/2).** The survey requires P_[δ] ∈ K^d, and defines K^d (section 2) as compact convex sets *with non-empty
  interior*. P_[1/2] = {0} is not in that class. The survey's own Theorem 30 includes δ = 1/2, so it must allow the
  degenerate body there. PROOF.md should say so in one sentence: "for δ = 1/2 we use, as Theorem 30 does, the degenerate
  body {0}". For δ < 1/2 the body has 0 in its interior, as claimed.
- **R2 (Borell at s = −∞).** PROOF.md cites Borell "in the form quoted in the survey, with s = −∞, i.e. density exponent
  −1/2". Read literally, the survey's density display assigns min{f(x),f(y)} to "s = −∞", which would be mere
  quasi-concavity. The correct statement takes the limit s/(1−ds) → −1/d. Cite Borell directly: a −∞-concave probability
  on ℝ^d not carried by a hyperplane is absolutely continuous, with density g^{−d}, g convex on an open convex set.
  Given absolute continuity, the density part has a short proof. At continuity points x, y take balls A, B of radii
  εf(x)^{−1/d}, εf(y)^{−1/d}. They have equal mass to first order, and λA+(1−λ)B is the ball of radius
  ε(λf(x)^{−1/d}+(1−λ)f(y)^{−1/d}), so f(z)^{−1/d} ≤ λf(x)^{−1/d}+(1−λ)f(y)^{−1/d}.
- **R3 (where β > 2 is used).** After smoothing, H grows quadratically and all integrals and the boundary term need only
  β > 3/2. β > 2 is used in exactly two places: domination by (1+|x|)^{−β} in Step 2(b), and θ = 1/(β−1) < 1 in Step 5.
  Step 5 says "→0, since β>2", which is true but hides this.

## 1. Source (arXiv:1809.10925, opened; arXiv title "Data depth and floating body")

- **Problem 7 (p. 38):** "Do the floating bodies of all centrally symmetric s-concave measures with full-dimensional support exist?"
- **Definition (p. 33):** "let P ∈ P(R^d) and δ > 0. We say that the nonempty convex set P_[δ] ∈ K^d is the floating body of P if for each supporting halfspace H⁺ of P_[δ] we have P(H⁻) = δ." "the floating body P_[δ] does not exist for δ > 1/2".
- **K^d (section 2):** "A convex body is a convex, compact subset of R^d with non-empty interior. ... We denote the collection of all convex bodies in R^d by K^d."
- **s-concave (p. 14):** "We say that P ∈ P(R^d) is an s-concave measure for −∞ ≤ s < ∞, if P(λA + (1−λ)B) ≥ min{P(A), P(B)} for s = −∞; P(A)^λ P(B)^{1−λ} for s = 0; (λP(A)^s + (1−λ)P(B)^s)^{1/s} otherwise, for all non-empty Borel sets A, B ⊆ R^d and λ ∈ [0,1]."
- **Theorem 30 (p. 38):** "Let P ∈ P(R^d) be a centrally symmetric s-concave measure with s ≥ −1 such that Supp(P) is a d-dimensional subset of R^d. Then P_[δ] exists for all δ ∈ (0,1/2]. As remarked by Bobkov [18], it is not known whether the restriction s ≥ −1 can be dropped."
- **Theorem 34 (p. 42):** "Let P ∈ P(R^d) have contiguous support, and let x_P ∈ R^d be the halfspace median of P. Then the following are equivalent: (FB1) For each δ ∈ (0,1/2) the floating body P_[δ] of P exists. (FB2) (4) holds true, and (31) P(H⁻) = sup_{x∈H} hD(x;P) for any H ∈ H with x_P ∉ H⁻, 1 − sup_{x∈H} hD(x;P) for any H ∈ H with x_P ∈ H⁻. Consequently, if (FB1) is true, then P is characterized by its halfspace depth, i.e. there is no other probability distribution with the same depth at all points in R^d."

"Full-dimensional support" means "support not contained in a hyperplane", the hypothesis used. Layout of formulas is restored from the PDF text.

**Existence ⇔ convexity.** The supporting hyperplanes of a compact convex K are exactly {u·x = h_K(u)}. So P_[δ] exists iff
some h_K satisfies P{u·x > h_K(u)} = δ for all u. The law has a density positive on an open convex set U, so u·x has
no atoms and its distribution function is strictly increasing on (−sup_U u·x, sup_U u·x), whether or not that is infinite.
Quantiles are therefore unique, h_K = q_δ is forced, and existence is equivalent to convexity of q_δ. Gaps, atoms and slab-like or
unbounded supports cause no trouble. The support is contiguous, so the Theorem 34 corollary is legitimate.

## 2. Reduction to the plane — correct

Two vectors span at most a plane, so convexity on 2-planes suffices. The restricted q_δ is the quantile function of the
marginal under T. s-concave ⇒ −∞-concave is trivial (power mean ≥ min). Marginals: T^{-1}(λA+(1−λ)B) ⊇ λT^{-1}A+(1−λ)T^{-1}B.
A marginal carried by a line would put supp P in a hyperplane, which is excluded. Borell with d = 2, s = −∞ gives exponent
−1/2, i.e. f = g^{−2}. In general β = 2 + 1/|s|, so −∞ < s < −1 is 2 < β < 3.

## 3. Approximation — correct

- Linear growth: {g ≤ 2g(0)} has finite area and non-empty interior, hence is bounded, and convexity along rays gives
  g(x) ≥ g(0)(1+|x|/R). (g^{−2} may be only barely integrable; that is harmless.)
- 2(a): g^{−β} ≤ g(0)^{2−β}g^{−2} is an integrable majorant for β ↓ 2. This order matters and is right: β is raised first,
  *then* g is smoothed. At β = 2 the majorant (1+|x|)^{−β} of 2(b) would not be integrable.
- 2(b): the Lipschitz regularisation, mollification (error ≤ n·n^{−2}) and added |x|²/n converge off the null set ∂U, with
  the stated majorant. Bounds (1) hold for each n; they are not uniform in n and need not be.
- Quantiles converge because the limit has positive mass in every strip next to the cutting line. Pointwise limits of
  convex functions are convex.

## 4. Formula for q+q″ — correct

Rederived: ∂_φN = M, q′ = M/ρ (chord centroid). Differentiating ∫(r−q′)f dr = 0 gives
−q″ρ + ∫(r−q′)[q∂_rf − (r−q′)∂_ωf]dr = 0, and ∫(r−q′)∂_rf dr = −ρ. Hence (q+q″)ρ = −∫(r−q′)²∂_ωf dr, which is (3).
∂_ωH is the derivative normal to the chord. With quadratic growth the integrand is O(r²·r^{−2β−2}·r) = O(r^{1−2β}).
In the limiting linear-growth case it is O(r^{1−β}), still integrable for β > 2. Boundary terms are as stated.

## 5. Lower bound (Step 4) — correct

The tangent inequality at X_s, evaluated at −X_{s′}, gives (5) with all signs as printed. **Evenness is used only here**,
through H(−X_{s′}) = a(s′), besides q_{1/2} = 0. The weight s²a^{−β−1} is positive, so (5) may be integrated for any
measurable choice of s′. The transport r ↔ t is well defined exactly because the origin of s is the centroid (4).
The "2q′" term integrates to zero: ∫s²a^{−β−1}a′ds = (2/β)∫s a^{−β}ds = 0, by (4) again. J is as printed.
r/t → 1 at 0 and stays bounded at infinity, so everything converges. The final division is by 2q > 0, i.e. δ < 1/2.

Without symmetry the argument has no replacement for (5), and the conclusion is false: my code gives a normalised second
difference of −1.87 for g = 1 + (gauge of a triangle), β = 2.5.

## 6. J ≥ 0 (Step 5) — correct

By hand: ṙ = a^β/r, ṫ = b^β/t; d(r²a^{−β})/dm = 2 − βra′/a, and the 2's cancel; β·(7) = Ė + Φ with Φ as in (8). sympy
confirms β·(7) − Ė − Φ = 0 identically. E = O(r³) at 0 and O(r^{3−2β}) at infinity. The two weighted AM–GM steps and the
factorisation (r^θ−t^θ)(r^{1−θ}−t^{1−θ}) are right.

The bound is sharp. Both AM–GM inequalities are equalities at the same κ = (t/r)^{(1+θ)/β}, so the stated lower bound is exactly
min_κ Φ. For β < 2 it is negative (β = 1.7, r = 1, t = 3: −0.9999). So β > 2, the full range of planar convex measures, is
exactly the range where this pointwise argument works. Nothing is hidden at s = −1.

## Why the older method would stop at s = −1

This is my explanation, not a statement checked in Bobkov's paper. The natural tool for half-planes turning about a chord
centroid is the Ball/Bobkov function θ ↦ (∫₀^∞ r^{p−1}g(rθ)^{−β}dr)^{−1/p} with p = 2. In the variable 1/r the weight is
t^{β−p−1}, and the Brascamp–Lieb argument needs β−p−1 ≥ 0, i.e. **β ≥ 3 ⇔ s ≥ −1**. The threshold is real: my search finds
convex g for which this function is non-convex at β = 2.1, 2.5 and 2.9 (normalised defects −0.47, −0.040, −0.0047, each
recomputed by a second quadrature), and none at β = 3.0 or 3.3. The new proof does not use that function. It
integrates the tangent inequality along the chord with a pairing adapted to the centroid, which needs only 1/(β−1) < 1.
So it avoids the obstruction rather than hiding it.

A consistency test: for f = (1+N)^{−β} and δ → 0 the theorem reduces to convexity of (∫_K|u·x|^p dx)^{1/p}, p = β−2 (I checked this
reduction). For 0 < p < 1 that is the range attributed in PROOF.md to Berck's theorem, which I did not open.

## 7. Independent numerics (floating point; support, not proof)

None of this reuses `nsw7/verify.py`. Run with the swarm venv's python; outputs are in the matching `.out` files.

- **check_direct.py**: g = max(c_i+|v_i·x|), dense among even convex g and generally not homogeneous. Half-plane masses,
  then quantiles, then q(φ+h)+q(φ−h)−2cos(h)q(φ), which tests convexity directly, kinks included, with no formula from
  the proof. Nine shapes (square, 1:50 rectangle, slabs, flat-topped, random), β = 2.05, 2.3, 2.8, δ from 0.49 to 10⁻⁴
  (0.01 at β = 2.05): 81 cases. Minimum normalised difference −9.5·10⁻¹², which is the rounding level of the root finder divided
  by h². The curvature from masses agrees with formula (3) to 4–5 digits.
- **check_adversarial.py**: Nelder–Mead over all parameters of polygonal g and the chord, using (3), β = 2.001 to 3.5.
  The infimum is 0, approached in degenerate shapes. Double-precision minima are ≥ −7·10⁻¹⁴, and all 21 minimisers
  recomputed with 30-digit arithmetic are ≥ 0. No violation. (Its "control A" allows chords on the wrong side of the median, so
  use the triangle control above instead.) "Control B" is the p = 2 test of the previous section.
- **check_smooth.py**: the sympy identities, and three smooth H at β = 2.05, 2.8, δ = 0.3. Masses against (3) agree to the
  O(h²) error of the difference; 2q∫ ≥ J; βJ = ∫Φ dm + E; Φ ≥ 0. My first version of this script disagreed badly with (3)
  for two of the shapes. The cause was my uniform quadrature grid missing thin ridges of the density; with panels graded
  towards the ridges the disagreement disappeared.

Discarded run: at β = 2.02, δ = 10⁻⁴ the code returned negative values, because q is of order 10^{200}, whose powers overflow double precision.
That corner is covered only by the proof and by scaling, not by numerics.

## 8. Priority (23 Dec 2026)

Searched: arXiv listing query; OpenAlex titles of all 64 works citing the survey and all 46 citing Bobkov 2010, plus a full-text
query on "floating body" "s-concave" (35 hits, titles); one zbMATH query (two others returned nothing usable); three Crossref
queries; general web searches; one web search restricted to hexagonmath.org and zenodo.org. Text searches of arXiv:2106.00616,
2612.09896, 2610.26108 and 2608.29972 show nothing on this question. **No answer to Problem 7 found.**

Not reached: Bobkov 2010 (author's page: 503 again, and a certificate error from curl; not pursued); full text of Nagy's
"Halfspace Depth" (WIREs 2025, 10.1002/wics.70038). Before any novelty claim, a person should read both, especially
Bobkov's section 6 and any remark there on s < −1.

## Not checked

Borell's theorem itself (used as cited); Berck's theorem; the two papers above; nothing was formalised in a proof assistant.
