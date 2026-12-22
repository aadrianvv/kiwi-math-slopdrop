# Referee report on `oupan/PROOF.md` (least area at constant k-width)

*AI-generated referee report, not peer reviewed. Date: 22 December 2026.*

## Verdict

| Claim | Verdict |
|---|---|
| Theorem 1, odd k (lens, b − sin b) | **Correct** |
| Theorem 1, even k ≥ 4 (three-arc body, b − sin b·√(1 − ¼ sin² b)); k = 2 is quoted | **Correct** |
| Theorem 2 (every real 0 < ℓ < π, uniqueness) | **Correct** |

I rederived every step and found no gap. The points under "Requested edits" are attribution and wording; none affects the result.
The k = 4 value 0.123901 below the claimed minimum is an artefact of the author's area quadrature. It is not a competitor.

## 1. Statement and source

* Ou–Pan p. 396 (3-1) and p. 399 (Theorem 3.2 and the Question) were read in the original. The definition, Λ, perimeter 2πΛ/k and the question (all k, no parity distinction) are as quoted. The paper answers no case beyond k = 2.
* Ou–Pan's Section 2 assumes smooth curves with p + p″ > 0, yet they name the Reuleaux triangle as the k = 2 minimiser, so the non-smooth closure is what is meant. In the literal smooth class the values are unattained infima. PROOF.md says so, but "mollify" alone can leave ρ = 0 on intervals. One must also mix in a little of the constant density 1/k, which preserves w_k ≡ 1.
* Reduction: Σ_j ρ(θ+2πj/k) = 1 with ρ ≥ 0 gives ρ(θ)+ρ(θ+π) ≤ 1 for even k, since π is a multiple of 2π/k. Perimeter is 2π/k. So the k-width class lies in 𝒞(2π/k), and the minimiser of the larger class lies in the smaller one.
* The two earlier notes agree with this result: same body, same formula for large even k, same lens for odd k, and A\* ~ 7ℓ³/192 (from A\* ≈ 7b³/24, b = ℓ/2).

## 2. Proof, step by step (rederived by hand)

* **(2), (3), (4).** Normalisations are right: |K−K| = 2|K|+2V(K,−K); kernel ¼|sin|; same-label pairs with factor ½.
* **Bang-bang.** The three linear constraints do not create intermediate values. If the pair (ρ(θ),ρ(θ+π)) is not a vertex of the triangle on a set of positive measure, the bounded perturbations supported there are infinite-dimensional, so one nonzero perturbation satisfies all three constraints. Intermediate values could survive only on an atom, and Lebesgue measure has none.
* **Multipliers.** (ℓ,0,0) is interior because ℓ < π, so the subgradient exists. The bounds 0 < λ < 1 and the nullity of {h = λ} hold.
* **Lemma 1.** F → −F along the loop checks, with (c₁,c₂,c₃) → (c₂,c₃,c₁) and g odd. In the limit ε → 0 the six points stay distinct (each of p₁, p₂, p₂−p₁ has D-norm 1), and strict convexity of D then keeps the normals distinct, so corners of D do no harm. V(H,−K) = |H| holds exactly. The hexagon inequality, its cyclic indices and the values r = 0, ∞ are right. The equality step correctly gives property (6) for K itself, not only for K′.
* **Section 4.** Moving the four switch points stays in 𝒞(ℓ), including at ends of gaps that contain a window boundary, because σ = 0 on the gap side. The constraint map has rank 3 and the constraints hold exactly along the curve, so W is the true second-order coefficient. κ = 0 at a B-gap end is harmless (h is C^{1,1}).
* **Lemma 2.** The bound on λ, the formula for L and the sign of R − L are right. The proof uses only 0 ≤ ρ ≤ 1 between the gaps, so an intervening window of the other label is allowed. Any two of the three windows can be made first and third.
* **Lemma 3.** κ₀, κ ≤ (1−λ)tan x and κ₃, κ ≤ (1−λ)tan y hold. W is affine in λ, and both endpoint inequalities check.
* **Section 6.** The case list is complete: α ≤ 1; if α = 1 and β ≥ 1, each window has two of the three boundaries as ends, so β = 1 and the A-gap is opposite. Case (ii): P(s₂) = P(s₁)+P(s₃), cross product ½ sin²b·tan d, and monotonicity in s₂ are right.
* **Section 7.** The closure relation, Q, M·P and the area formula are right. The area is strictly increasing in cos γ, and the move keeps closure and perimeter exactly.
* **Section 8.** (*), concavity in ξ, the derivative at ξ = 1, the exceptional case x₁ = x₂+x₃, and the one-equality case (signs of ∂Φ) are right.
* **Section 10 (odd k).** Correct. The critical bodies are exactly the regular n-arc bodies, and f(n) decreases, so n = 2 wins.

## 3. Numerics

Scripts are in this folder; floating point or high precision, not used as proof.

**Three-arc body** (`review_check.py`). Closed formula, ½∫hρ and a 10⁵-vertex polygon agree:

| k | area | largest deviation of w_k from 1 (7 angles, 30 digits) |
|---|---|---|
| 4 | 0.123960335631 | 2·10⁻³¹ |
| 6 | 0.039475857322 | 1.4·10⁻³⁰ |
| 8 | 0.017086306284 | 4·10⁻³¹ |

**The k = 4 discrepancy** (`review_grid.py`). The author's search evaluates area by an FFT sum that is not the area of the piecewise-constant-ρ body. For the same N = 120 body that sum gives 0.123901, while its exact area (vertices plus circular caps) is 0.124047, above A\*. Exact areas of the best grid bodies found:

| N | 120 | 240 | 480 | 960 | A\* |
|---|---|---|---|---|---|
| k = 4 | 0.124047 | 0.124000 | 0.123976 | 0.123963 | 0.123960 |
| k = 6 (N = 180, 360, 720) | 0.039531 | 0.039494 | 0.039477 | – | 0.039476 |

All are above A\* and approach it. The error is not a clean power of N, because it depends on how the switch points fall on the grid, so I did not Richardson-extrapolate. For k = 4 the exact constant-4-width class gives the same four values. N = 1920 was not run.

**Continuous search** in 𝒞(2π/k): 4–12 intervals mod π with random labels, exact area, switch points optimised under exact constraints, 250 starts per k.

| k | feasible runs | ended at A\* (within 10⁻⁷) | lowest value minus A\* |
|---|---|---|---|
| 4 | 173 | 173 | −8·10⁻¹⁶ |
| 6 | 151 | 149 (other two higher, ≥ 0.039880) | −1·10⁻¹⁶ |
| 8 | 150 | 150 | −2·10⁻¹⁶ |

**Conclusion: the k = 4 minimum found is 0.123960; no lower competitor.**

**Odd k:** grid search in both classes gives exactly the lens value for k = 3 (0.18117215) and k = 5 (0.04053328).

**Section 3 and 5 inequalities** (`review_ineq.py`): 60 digits, 60000 configurations including nearly degenerate ones, no violation. The author's printed ratio "1.000000" is a degenerate limit approached from below.

**`verify.py`:** read and rerun; ALL PASS, with and without `--search`. Its symbolic part tests the identities the proof uses.

## 4. Priority

* No determination of the minimum for k ≥ 3 was found. Searched: web, arXiv, Crossref, zbMATH Open, Zenodo, hexagonmath.org, and the 18 papers citing Ou–Pan in OpenAlex (titles, plus citation contexts where Semantic Scholar has them; not all full texts). D. Zhang (Beitr. Algebra Geom. 57, 2016) restates the question as an open "Problem 1".
* **Pan–Zhang–Chao (DCDS-B 2016): full text still not obtained** (the publisher's PDF endpoint returned an empty file). From the abstract, odd-n constant biwidth reduces to Blaschke–Lebesgue. That fails for k-width, where the odd minimiser is a lens, so the two notions differ at least for odd n. For even n the abstract claims only a lower bound. The definition of biwidth should still be read before any novelty claim.
* **Lemma 1 is essentially classical.** Malagoli (Rend. Istit. Mat. Univ. Trieste 39, 2007, 407–420) quotes as the "Sholander–Chakerian Theorem" that the least-area body with a given width function is a triarc. The sources are Sholander, Trans. AMS 73 (1952), and Chakerian, Pacific J. Math. 19 (1966); Ohmann's "allgemeines Reuleauxdreieck" is the same object. I did not read those originals.
* Malagoli also uses the same cap ρ(z)+ρ(−z) ≤ k, but with prescribed minimal width instead of perimeter, so that paper does not contain Theorem 2.
* The odd case follows quickly from the Borisenko–Drach reverse isoperimetric theorem, as PROOF.md says. The new content appears to be Theorem 2, hence even k ≥ 4.

## 5. Requested edits (none mathematical in substance)

1. Credit Sholander, Chakerian and Ohmann for Lemma 1, and cite Malagoli for the curvature cap.
2. Section 11: replace "the differences are of the size of the grid error" by the explanation above, and compute exact areas in `verify.py --search`.
3. Section 10: for λ = 1 the inequality h(t+τ) < λ is an equality at τ = π; write 0 < τ < π. The contradiction is unchanged.
4. Section 0: the smooth-class remark needs mixing with the constant density as well as mollifying.
5. Give a reference for the monotonicity lemma in Step 1 of Lemma 1.

## 6. Not checked

* Full text of Pan–Zhang–Chao, Zhang 2016, Sholander 1952, Chakerian 1966/1967, Ohmann; the k = 2 theorem is taken as quoted.
* No formal or interval-arithmetic verification. My agreement rests on a hand rederivation plus the numerics above.

Rerun: `python review_check.py 250` (about 2 min), `python review_grid.py` (20 s), `python review_ineq.py` (2 min); needs numpy, scipy, mpmath.
