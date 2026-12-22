# Referee report on `../feldman2/PROOF.md` (Feldman's Question 2)

*AI-generated review, by a referee who did not write the proof. Not a substitute for peer review.*

## Verdict

| Part | Verdict |
|---|---|
| (A) positive harmonic functions on D \ E are area-integrable | **correct** |
| (B) the same for D minus tiny closed discs, constant 10π | **correct** |
| (C) no map with \|φ′\| ≤ C(1−\|z\|)^{α−1} into D \ E gets near ∂D | **correct** |
| "Question 2 as worded has a negative answer" | **correct**; (A) + (C) suffice, and (B) + (C) answer it without punctures |

No gap was found and no fix is required. Each step was rederived by hand. Optional wording changes are listed at the end.

## 1. The statement

Checked against the author's PDF.

* Question 2, Theorem 1.3(a), Corollary 2.8, the definitions of Hᵖ(G) and Lᵖₐ(G), and the convention on "multiplier" are quoted correctly.
* Corollary 2.8 and Question 2 take φ to be any analytic function on D. Injectivity is not assumed, and G = φ(D) is an exact equality. The proof uses only φ(D) ⊆ D \ E and sup|φ| = 1, so it excludes more than exact equality.
* The paper says "region in the complex plane" and puts no condition on boundary components. So punctures are allowed and D \ E answers the question as worded.
* A reader may still call D \ E degenerate: E is removable, so H²(D \ E) = H²(D). G′ removes that objection. It is open and connected, and it is the interior of its closure. Its complement in the sphere consists of {|w| ≥ 1} ∪ {∞} and disjoint closed discs of positive radius, each isolated from the others. As G′ ⊂ D \ E, (C) applies to it.
* Feldman remarks that every bounded region is φ(D) for some φ of essentially bounded valence. This is consistent with (C): by his Theorem 2.3 such a φ gives a multiplier only if it is Lipschitz of order ½, which (C) forbids here.

## 2. Part (C)

* Ring n has width 2^{−n−1} = 4sₙ. For w at distance sₙ to 2sₙ from the inner edge, the vertices of its lattice square lie within √2δₙ < sₙ of w, so between distance 0 and 3sₙ from the inner edge. All four are in E.
* Comparison with ℂ \ {p,q} for adjacent vertices gives density ≥ c₀/δₙ, with |ζ| ≤ √2 and ζ ≠ 0, 1. c₀ > 0 by continuity and blow-up at 0 and 1.
* Crossing argument: the last point z₁ before the first point z₂ exists by continuity, and the image between them stays in the annulus and has length ≥ sₙ. sₙ/δₙ = 2·2ⁿ, so log((1+|z₂|)/(1−|z₂|)) ≥ 2c₀2ⁿ.
* Then |φ(z) − φ(z₂)| ≥ sₙ along the same radius, against (C/α)2^α exp(−2αc₀2ⁿ). This is false for large n.
* n depends on φ (through φ(0), C, α), but E does not. This is the right order of quantifiers. Neither injectivity, nor surjectivity, nor boundary behaviour of φ is used.

## 3. Part (A)

Bôcher's theorem gives c_e ≥ 0, so u extends superharmonically to D. The base point 0 is not in E (|e| ≥ ½). Integrating the circle means gives π u(0), and E has area 0. The passage to Hᵖ is correct, including f = 0.
For Question 2 alone there is a shorter route: isolated points are removable for H², so H²(D \ E) = H²(D) ⊂ L²ₐ(D).

## 4. Part (B)

* **Radii.** The discs B̄(eⱼ,dⱼ) are disjoint, avoid 0, and are locally finite in D. g_D(z,eⱼ)/g_D(z,0) tends to 0 at 0 and to the Poisson kernel, uniformly, at ∂D. So Kⱼ is finite and positive, and (2) can be met.
* **Step 1.** The termwise bound gives locally uniform convergence on G′, and near 0 the maximum principle does. h is bounded below. The boundary of G′ is exactly ∂D and the circles, by local finiteness. At every boundary point only g ≥ 0, S ≥ 0 and (2) are used, so irregular points cannot matter (whether or not g → 0 there), and neither does the accumulation of discs at ∂D. The minimum principle for bounded regions applies.
* **Step 2.** The normalisation −ΔT = 1 is right. T ≤ T_D ≤ ½g_D(·,0) ≤ g outside the discs. T → 0 at each inner circle by comparison with D \ B̄(e,ε). τ has the stated properties, and τ ≤ (d²−ε²)ℓ/4. The constants m ≥ (3/8)x, M ≤ (5/3)x, M/m ≤ 40/9 and d²/(4m) ≤ x/24 ≤ 1/48 were recomputed. Sum < 4.47 < 5.
* **Step 3.** The balayage facts are standard. u is bounded on Ω̄ₖ, so uₖ is a potential. uₖ is harmonic on Ωₖ (where it equals u) and off Ω̄ₖ, so μₖ sits on ∂Ωₖ, where (3) holds. Tonelli and the symmetry of g_{G′} give 10π u(0), using 0 ∈ Ω₁ ⊆ Ωₖ.

## 5. Consistency with the positive results

* Simply connected G, and the repository's note on finitely many complementary components: no conflict. (C) needs a net in rings with n → ∞, so infinitely many components. The note says explicitly that it draws no conclusion for infinitely many. Its proof was not refereed here.
* Test map: D \ {0} = φ(D) with φ = exp∘h, h conformal onto {Re < 0, |Im| < π+δ}. At the two corners |φ′| is of order |z−z₀|^{−1/2}, which is a multiplier singularity. At the infinite end |φ| is of order |z−z₁|^{2+2δ/π}, so φ′ is bounded. One puncture costs a bounded factor in the hyperbolic density at fixed distance; the net costs 1/δₙ over a length sₙ ≫ δₙ.
* The constant in (C) is of the expected size: a simply connected corridor through ring n has width about δₙ and length at least about sₙ, which also gives 1−|z| ≤ exp(−c2ⁿ).

## 6. Computations

* The author's `check.py` was rerun: `all checks passed`, c₀ (grid) ≈ 0.1606.
* `referee_check.py` (here; needs mpmath; last line `ok`) recomputes the density from theta functions, not from the author's formula. It confirms curvature −1 numerically (Δ log λ = λ²) and λ(−1) = 4π²/Γ(1/4)⁴ = 0.22847…. The value 4.3769 = Γ(1/4)⁴/(4π²) is the reciprocal of this, not the density.
* Minimum over |ζ| ≤ √2 is ≈ 0.1606, at ζ = −√2 on the grid. Hempel's explicit bound, quoted from memory and in curvature −1 form, λ(ζ) ≥ 1/(|ζ|(|log|ζ||+4.3769)), gives c₀ ≥ 0.1497. It was confirmed at sample points. The proof needs only c₀ > 0.
* These are floating-point checks. g_{G′} and T were not computed.

## 7. Priority

No earlier answer to Question 2 was found.

* **Searched:** web (3 queries); arXiv API (8, 4 of them empty); OpenAlex (4, plus the titles of the 23 works it lists as citing Feldman 1999); Crossref (2); zbMATH Open (3, two of them nearly empty); Zenodo (3, unhelpful); hexagonmath.org (4 phrases with no hits, and first pages for "Hardy", "Bergman", "Feldman", "Carleson"); the title list on Feldman's site.
* **Nearest work:** papers on the Hardy number and Bergman number of plane domains (arXiv:2210.12190, 2409.09150, 2504.04207, 2607.14265). They treat which Hᵖ and Bergman spaces contain all maps into a domain, a different question. The full texts of 2504.04207 and 2607.14265 do not contain "Feldman"; 2409.09150 could not be downloaded, and 2210.12190 was judged by its abstract page.
* **Not searched:** MathSciNet, Google Scholar, theses. Citing papers were judged by title only.

"No earlier solution found" is the right wording. The argument is short, so a specialist may know it.

## 8. Not checked

* The proofs of the cited theorems (Bôcher, Schwarz–Pick for hyperbolic metrics, the Armitage–Gardiner facts; the last were recalled, not looked up).
* The finite-connectivity note, and Remark 4 of PROOF.md, which its author marks as not worked out.

## Optional wording changes

1. Say in the corollary that only sup|φ| = 1 and φ(D) ⊆ D \ E are used.
2. Mention the short route to (A) given in Section 3 above.
