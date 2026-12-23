# Second referee report: gardnerperim (R³) and gardnersections (Rⁿ, n ≥ 4)

AI-generated review, 23 December 2026. Not human peer review.
Sections 1–7 were written before opening the two earlier referee reports and before reading "Remarks added after the review"
in gardnerperim/PROOF.md. Section 8 compares.

## 1. Verdict

| claim | verdict |
|---|---|
| gardnerperim Theorem 1 (R³, equal perimeters, K₊ ≠ K₋) | **correct**; no gap found |
| gardnerperim Theorem 2 (non-congruent pair) | **correct** |
| gardnersections Theorem 1 (n ≥ 4, V₁ of central hyperplane sections), with the repair | **correct**; without the repair the choice of θ_± is unjustified |
| gardnersections Theorem 2 (non-congruent), with the repair | **correct** |
| the repair itself | **correct** (checked line by line, Section 4) |

"Correct" means: I rederived or followed every step by hand, relying on the cited standard theorems listed in Section 7.
Neither proof is computer-assisted: the sign change is an analytic limit as a → ∞. All numerics below are supporting evidence.

## 2. Statement and consistency with known theorems (R³)

Class: origin-symmetric, C⁸ boundary, positive curvature, dihedral symmetry D_{nh}, n ∈ 4N, close in H¹⁰ to one special very long body of revolution.

* **Bodies of revolution** (Howard–Nazarov–Ryabogin–Zvavitch). No conflict, and the proof can show it directly (it does not say so). For mode 0,
  T₀ = 1 and the equation 𝒯g = 0 is ∫_0^{√z} k g dt = 0 for all 0<z<1 with positive diagonal: an Abel–Volterra equation, so g = 0. So mode 0 is
  invertible at every θ, uniformly by compactness, F is injective near ρ_θ among bodies with the same axis, and the small f of Prop. 4.1 is never rotation invariant.
* **Polytopes** (Yaskin): the bodies are smooth. **Ball**: neither body is a ball, and nothing is claimed about a ball. DF(1) is a multiple of the Funk
  transform, an isomorphism, so there is no pair near the ball; the pair lies near a body with singular DF. **Rusu**: only analytic deformations of the ball.
* **Ryabogin–Yaskin, arXiv:1201.0544, Thm 2.4**: pairs with equal V_i of all sections, but not origin-symmetric. No overlap.
* **Rigidity**: the claim forces DF to have a kernel at some body of revolution. Confirmed numerically without the reduction (Section 5).

## 3. gardnerperim, step by step

| section | status |
|---|---|
| 1: perimeter functional, A-reduction, B = J²q(q+q″)/\|A(qw′−q′w)\|³, revolution formulas for μ, λ, x | rederived independently |
| 1: family q_θ, convexity | rederived |
| 2.1: L² → H^{1/2} bound | followed and agree |
| 2.2: T_b elliptic, order −1/2, index 0 | agree; standard (Funk transform on RP² has a canonical-graph relation), cited |
| 2.3: F is C¹ from H¹⁰ to H^{10.5} | followed and agree. **No derivative loss**: the terms with 10 derivatives on one factor are 𝒢_ρf+𝒢_p∂f, one integration by parts on the circle removes the extra derivative, the Radon-type smoothing gives the 1/2. No Nash–Moser needed |
| 3: blocks, uniform M | rederived |
| 4.1: parity −1 gives F(ρ̃+f) = F(ρ̃−f), f ≠ 0 | rederived. Not a "singular derivative" argument: G(θ,f) = ½[F(ρ̃+f)−F(ρ̃−f)] has the trivial branch f=0; Lyapunov–Schmidt, then the Brouwer degree on a small ball would be constant in θ but changes sign. No properness, transversality or simple kernel is needed. f ≠ 0 gives different sets at once |
| 4.2: some n ∈ 4N has parity −1 | rederived (descending induction correct, including p₀) |
| 5: exceptional a countable, exceptional θ finite | rederived; analyticity in θ is genuine because the gauge q_θ (not ρ_θ) is affine in θ and B is analytic in the 2-jet of q |
| 6 (i)–(iv), dim N = 2, 2×2 determinant, Prop. 6.1 | rederived, including v²u″−3vu′+(15/4)u = 0 with exponents 3/2, 5/2 |
| 7.1 normal form, (7.3) | rederived |
| 7.2 Lemmas 7.1, 7.2 | rederived (k̂ = √π U(½,0,P), k̂(0)=2, density n(s)>0) |
| 7.3 Lemma 7.3, (7.4), (7.5) | rederived |
| 7.4 Lemmas 7.4, 7.5, (7.7), Ψ₀′(0)=0 | rederived |
| 7.5 Lemma 7.6, ODE k̂ĥ″−6k̂′ĥ′+k̂″ĥ=0 | rederived |
| 7.6 κ₀(0,0) = 12θ−6 and error terms | rederived; also confirmed numerically |
| 8 non-congruence | rederived (normaliser of D_{nh} is finite for n ≥ 4; Montgomery–Zippin used correctly) |

Non-congruence is a real issue and is properly handled. In Theorem 1, if the kernel is only in mode 4 and f is odd under rotation by π/4, then K₋ is K₊
rotated by π/4. Section 8 excludes this by first adding a small fixed η with a mode-n component.

## 4. gardnersections, step by step

| section | status |
|---|---|
| 1, 2 (V₁ functional, order −γ, C¹ without loss) | rederived; D^jF is symmetric, so the factor of highest order can always be put in the undifferentiated slot |
| 3 (multiplicities 1+⌊m/N⌋, Prop. 3.3) | rederived |
| 4 (Gegenbauer P₄, dim N = 2, Prop. 4.2) | rederived for all n; coefficients −3n(n−2), (15/4)n(n−2) checked |
| 5.1 (analytic dependence) | **wrong as written**, corrected by the repair |
| 5.2 (5.3)–(5.5) | rederived |
| 5.3 (5.6)–(5.14) | (5.6), (5.7), (5.9), (5.11), (5.14) rederived; (5.8) and the size estimates (5.12) followed |
| 6 (𝔢, second-kind equation (6.2), decay, nondegeneracy) | rederived |
| 7 (G₂ ≠ 0, D_θ ∼ −θG₂κ²ε) | rederived |
| 8 | rederived, also for the new ends |
| 9.1 | agree. 9.2–9.4 are remarks and heuristics; not checked |

**The repair, line by line.**
1. *The error is real.* For compactly supported g the radial function is only C^∞ in θ along a fixed ray, and a C^∞ family of index-0 operators can be singular on an infinite set.
2. *Convexity and curvature.* 1/ρ^σ is a convex combination of two gauges. A smooth gauge has positively curved unit sphere iff its Hessian is ≥ 0 with kernel exactly the radial line, and this property is convex. Correct.
3. *Function of t², smooth.* Yes.
4. *Analyticity in σ.* The gauge is affine in σ, and the weight ⟨x,n⟩G dS/dw is a real-analytic function of its 2-jet (algebraic, with square roots of positive quantities only). So σ ↦ b_σ is
   analytic into C^M, and by Lemma 2.1 the operators L² → H^γ are norm-analytic. Invertibility there and on H^k → H^{k+γ} is the same by Lemma 2.2. Correct.
5. *Finitely many modes.* The M of Prop. 3.3 comes from compactness of the parameter interval, so it exists for the whole concatenated path. (The text should say M is chosen for the new path.) Correct.
6. *Discreteness.* Each block m ≤ M is analytic near [0,1] and invertible at σ=0 (a was chosen that way), so it is singular at finitely many σ. Correct.
7. *Mode 4 near σ=1.* D_{±1} ≠ 0 by Prop. 7.1, so mode 4 is invertible at σ=1 and, by openness, on [σ_±,1]. σ_± can be chosen there with all modes invertible. Other modes may be singular at σ=1; this does no harm.
8. *Parity.* Parity is multiplicative under concatenation when the joints are invertible. For mode 4 the joints are invertible, the added pieces give +1, the middle gives sign(D₋₁D₁) = −1.
   Prop. 3.3 needs all even modes invertible only at the two outer ends. Correct.
9. *Section 8 at the new ends.* Both gauges equal the ellipsoid's near the poles, ρ^σ ≤ max(ρ₀,ρ₁) < a elsewhere, so ±e_n are still the only farthest points. η has compact support in t ∈ (−1,1). Correct.
10. *"The R³ proof is not affected."* Correct: q_θ = 1−θω⁴χ(ω/δ₀) is affine in θ. (More precisely the gauge is linear in θ, not the radial function.)

## 5. Independent numerics (floating point or multiprecision, not certificates)

None of the authors' or the first referees' scripts were used. Files are in this folder.

**Reduced determinant, R³** (`det_mp.py`, 60-digit arithmetic; quadrature and collocation errors controlled by refinement, not enclosed). Cutoff exp(−(ω/0.2)⁶); a⁴D_θ/Δ₁₁² in a basis fixed by value and second derivative at the equator:

| a | θ=0 | θ=½ | θ=1 |
|---|---|---|---|
| 40 | −1.8192 | −0.3514 | 1.1074 |
| 160 | −1.6796 | −0.0133 | 1.6495 |

This is proportional to 12θ−6 up to a correction that decreases with a. The margin at large a is comfortable, but the determinant is a cancellation of relative size a⁻⁴,
so double precision is marginal at a=160 (it gave values off by up to 0.2 at one resolution). At a=160, 40 collocation functions were not enough (−0.898, 0.766, 2.427); 50 were. A run with 60 was not finished.

**Full mode-4 operator, no reduction, R³** (`full3.py`). a=40, same family: the sign of det(R⁻¹T_B) is + for θ ≤ 0.60 and − for θ ≥ 0.64 at 40, 52 and 64 functions. The reduced determinant vanishes at about 0.62. This tests Section 6 and Prop. 6.1.

**Full mode-4 operator, n = 4, 5, 6** (`linN.py`; kernel straight from the principal curvatures of the sections; W = ½(1−2z²)e^{−z²}, rapidly decaying rather than compactly supported).
Sign change between θ=0.25 and 0.5 at a=16, none for θ ∈ [−1,1] at a=8. Crossing θ*(a) (30 and 38 functions):

| a | 12 | 16 | 24 | 32 |
|---|---|---|---|---|
| n=4 | 0.578, 0.578 | 0.286, 0.286 | 0.114, 0.115 | 0.052, 0.063 |
| n=5 | 0.579, 0.579 | 0.289, 0.289 | 0.116, 0.117 | 0.118, 0.060 |

θ*a² is about 83, 73, 66, 64 for n=4: the O(ε) drift of the zero towards θ=0 that (7.8) predicts. a=32 is not converged.

**An explicit pair in R³** (`pair3.py`, `study3.py`, output `study3.txt`; independent check `verify3.py`, `verify3.txt`; data `pair_n40_J4.npz`).
Gauges (before stretching the axis by a=10): p_± = 1 − θω⁴e^{−(ω/0.45)²} + 2·10⁻⁴ r⁴e^{−(t/0.2)²}cos4φ ± f(t,φ), θ and f unknown, the mode-4 part of f fixed to 10⁻³ at the equator. The checker uses only values of p_±, random planes and a
different parametrisation, with spectral differentiation.

| axial functions × azimuthal modes | θ | sup\|p₊−p₋\| | max\|L₊−L₋\| off grid | volume difference |
|---|---|---|---|---|
| 20×3 | 1.2330 | 2.005e−3 | 3.9e−7 | 8.1e−6 |
| 24×3 | 1.49005 | 2.005e−3 | 4.5e−8 | 7.06e−6 |
| 28×4 | 1.491048 | 2.005e−3 | 8.8e−10 | 7.05e−6 |
| 34×4 | 1.491049 | 2.005e−3 | 4.1e−11 | 7.05e−6 |
| 40×4 | 1.491047 | 2.005e−3 | 3.1e−11 | 7.05e−6 |

With 600 planes the last pair still gives 3.1e−11 (relative 7.7e−13; perimeters range from 6.28 to 40.67). The sampled minimum of p+p″ is 0.43 and 0.46, so both bodies are convex, and the stable volume difference shows they are not congruent.

*Why the size of the discrepancy matters.* The problem is badly conditioned: with θ held at a wrong value, the best f of the same size still gives a linearised discrepancy of only 6·10⁻⁸ (θ=1.4) to 9·10⁻⁷ (θ=0), against 1·10⁻¹³ at the singular θ.
So a discrepancy of 10⁻⁷ would have been no evidence at all. The pair is about three orders of magnitude below that floor, at fixed separation.

**Runs that failed or were discarded** (all faults of my code or choice of body, none of the proofs):
* my first two versions of the full operator gave meaningless signs (collocation points at the wrong end, then no resolution near the pole);
* superellipsoid-type barrels gave no crossing for a ≤ 20 or 24;
* the first pairs (a=20) either were not convex or stalled at 10⁻⁷–10⁻⁶ from an ill-scaled solver. The body was then changed to a smoother one with a=10. The table above is the final configuration only.

**The repair segments** (`repair_check.py`, output `repair_check.txt`; n=4). At a=12 the sampled profiles at σ=¼, ½, ¾ are strictly concave (min −a²r_zz between 0.63 and 0.96) and stay inside the ball of radius a away from the poles.
At a=16 the full mode-4 sign on the segment to θ=−1 is constant, and on the segment to θ=+1 it is + for σ ≤ ¼ and − for all sampled σ from ½ to 1. So mode 4 has the same sign near σ=1 as at σ=1, as the repair needs. The mode-4 change occurs inside the
θ=+1 segment, as it must, since the ellipsoid sits close to the crossing on the θ-path; the repair uses only the part near σ=1.

**Other modes really do change sign.** For n=4, a=16 the full mode-6 sign at θ = −1, 0, 1 is −, +, + (stable for 32, 38, 44 functions; not converged at 22 and 26, so the mode-6 entries of `repair_check.txt`, made with 26, should be ignored).
Mode 2 is + at all three, mode 4 is +, +, −. So the induction of Prop. 3.3, which tolerates sign changes in other modes, is needed in practice and not only in principle.

**First referee's compact body in R³** (`first_ref_crossing.py`): for q+q″ ∝ 0.02+sin²⁸ω my operator changes sign between a=1.600 and 1.605, consistent with the claimed a = 1.60323.

## 6. Source, status, novelty

* Gardner's update, **version 3.0, 14 September 2026, p. 12**, read directly: "The problem as stated, in all its versions, is still open." It cites Howard et al. (C¹ star bodies of revolution in E³), Yaskin (polytopes) and Ryabogin–Yaskin (non-centred pairs). The PROOF.md files quote it correctly.
* Rusu's thesis, read directly: the quotation of the problem and "This is not even known when one of the bodies is the Euclidean ball" are accurate; Problem 7.6, p. 289.
* Rusu's thesis and Ryabogin–Yaskin state the generalisation to V_i in Rⁿ. The Rⁿ theorem settles the case i=1, k=n−1 only.
* Search on 23 December 2026 (web, also restricted to hexagonmath.org and zenodo.org; arXiv API; OpenAlex; Gardner's research page): no solution of Problem 7.6 found. The Zenodo API query returned only irrelevant records and the Crossref query returned nothing.
* Nearest new item, not cited in the PROOF.md files: "What maximal section perimeters fail to determine" (Zenodo 10.5281/zenodo.24913750, 7 December 2026). It concerns the **maximal** perimeter over parallel planes, for bodies that are not origin-symmetric. I read only its abstract; it is a different problem but should be cited.

## 7. Corrections suggested (none affects the theorems)

1. gardnersections, 5.1 and the end of Section 7: put the repair into the text. A reader of the main text still meets the false sentence "depends on θ real-analytically". Say that M is chosen for the concatenated path.
2. gardnersections, Section 10: "No independent referee has read this file" and "No pair of bodies was computed" are out of date.
3. gardnerperim: add the mode-0 remark of Section 2, which makes consistency with Howard–Nazarov–Ryabogin–Zvavitch a proved statement.
4. gardnerperim, Theorem 1: say that the pair may consist of rotated copies, and that Theorem 2 is the substantial statement.

**Not checked:** the original texts of Guillemin, Quinto, Fitzpatrick–Pejsachowicz and Montgomery–Zippin (used as I know them); Gardner's book; the Howard–Nazarov–Ryabogin–Zvavitch preprint; gardnersections 9.2–9.4;
no interval-arithmetic certificate was made, since the proof does not need one. No pair in Rⁿ, n ≥ 4, was computed by me.
A human specialist in Radon-type transforms should still read Lemma 2.2 and Prop. 2.3 of both files, on which everything rests.

## 8. Comparison with the earlier referees

Read only after Sections 1–7 were written; afterwards I added the two last items of Section 5 and this section.

* **No disagreement on any verdict**, for either file. I found no error that they missed. The false analyticity claim was theirs to find; I confirm both the error and the repair. My additions to the repair are only wording (M for the concatenated path; mode 4 is the only mode that must be invertible at the joints).
* First R³ referee: rederived the same steps. Their numerical pair is congruent (a 45° turn) and so supports Theorem 1 only. **The pair here is non-congruent and supports Theorem 2 in R³**, which had no numerical test. Their crossing at a ≈ 1.603 is reproduced by my code to the resolution stated.
* First Rⁿ referee: crossing at a=12 for the author's bump and a numerical pair in R⁴. My sign changes use a different profile and include n = 5 and 6 with the full operator, which they had not done. I did not rerun their pair.
* They note that the Zenodo record 24913750 has been removed; I read its abstract through OpenAlex only.
* Independence is limited: all referees and authors are AI systems, use the same textbook theorems, and may share blind spots. Two agreeing AI reports do not replace a human expert.
