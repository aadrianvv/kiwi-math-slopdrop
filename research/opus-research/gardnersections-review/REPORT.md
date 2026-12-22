# Referee report on `gardnersections/PROOF.md` (mean width of central hyperplane sections, n ≥ 4)

AI-generated referee report, 22 December 2026. Not peer reviewed. Refers to PROOF.md with md5 4dc184fc3e05148b8a9cc70e79408fa8.

## Verdicts

| claim | verdict |
|---|---|
| Theorem 1 | **correct with one fix**: a false analyticity claim is used in the last step (Section 1 below); the repair is a few lines and uses only what is in the file |
| Theorem 2 | **correct**, given Theorem 1 with that fix |
| Proposition 9.1 | **correct** |

I rederived Sections 1-8 and 9.1 by hand and found no other gap. Independent floating-point numerics agree with every quantitative claim tested and
produced a numerical non-congruent pair in R^4 (evidence, not proof). A human expert should still read the proof before any public claim.

## 1. The error, and its repair

**Where.** Section 5.1, last sentence ("ρ_θ ... depends on θ real-analytically (in C^∞), by the implicit function theorem"), used at the end of Section 7
("The weights b_θ ... depend real-analytically on θ ...; invertible at θ=0, so for all but finitely many θ") to choose θ_± with *all* even modes invertible.

**Why it is false.** On a fixed ray z solves z = √η (r_0(z) − θ a^{-2} g(z)), so θ = −a²(z/√η − r_0(z))/g(z). Hence θ ↦ z is real-analytic only where g is
analytic. g'' = W has compact support, so g is not analytic at the edge of its support. The dependence on θ is C^∞, not analytic, and a C^∞ family of operators can be
singular on an infinite set of θ. So the existence of θ_± is not proved as written.

**Repair (checked).** Smooth dependence is enough for everything else (Props. 3.2, 3.3, 4.2, 7.1 need only C^∞-continuity).
Fix a ≥ a_0 with the ellipsoid operator invertible in all even modes (this step is fine: ellipsoids do depend analytically on a). For the end θ=1 let
1/ρ^σ = (1−σ)/ρ_0 + σ/ρ_1, 0≤σ≤1. This is a segment of gauges, so K[ρ^σ] is convex with positive curvature. ρ^σ is a function of t² and is real-analytic in σ with values in C^∞.
b_ρ is a real-analytic function of the 2-jet of ρ, so all operators are norm-analytic in σ and invertible at σ=0. Only finitely many modes matter (compactness), so all
even modes are invertible for all but finitely many σ. By Prop. 7.1 mode 4 is invertible at σ=1, hence on [σ_+,1] for some σ_+<1; choose σ_+ there with all modes invertible. Do the same at θ=−1. Use the path
ρ^{σ_−} → ρ_{−1} → (ρ_θ, θ from −1 to 1) → ρ_1 → ρ^{σ_+}. Mode 4 is invertible on the two added pieces, so its parity on the whole path is still sign(D_{−1}D_1) = −1, and all even modes are
invertible at both ends. Prop. 3.3 applies. Section 8 works with these ends too. For its symmetry argument, all bodies on the added pieces are the ellipsoid near the poles and their radial function is maximal only
at ±e_n for a large, since ρ^σ ≤ max(ρ_0, ρ_1). ([GP] is not affected: its family is linear in θ.)

## 2. Statement and scope
- Quotes in Section 0 of PROOF.md checked against the sources. Gardner's update 3.0, p. 12: "For the more general problem in E^n, Yaskin obtains an affirmative answer when L1 and L2 are convex polytopes" and
  "The problem as stated, in all its versions, is still open." Rusu, Conjecture 1 (1 ≤ i ≤ k−1 ≤ n−2): V_i of all k-dimensional central sections. Ryabogin-Yaskin: "can also be generalized to higher dimensions and all intermediate intrinsic volumes V_i".
- Also Ryabogin-Yaskin-Zvavitch, survey "Harmonic analysis and uniqueness questions in convex geometry", Question 1: 1 ≤ i ≤ k ≤ n−1, V_i(K∩H)=V_i(L∩H) for all H in G(n,k); "The problem is open, except for some particular cases."
  Theorem 1 answers it negatively for k=n−1, i=1, n ≥ 4. PROOF.md should cite this question.
- **Wording.** Gardner's own text is about perimeters in R³ (then star bodies in R^n). The V_1, n ≥ 4 case is a published *generalisation* (Rusu; Ryabogin-Yaskin; Ryabogin-Yaskin-Zvavitch), whereas polytope results in R^n are for *surface area*.
  I did not see the book, so I cannot confirm that Gardner's "all its versions" includes V_1 for n ≥ 4. Say "disproves the i=1, k=n−1 case of the generalisation", not "one version of Gardner's Problem 7.6" without qualification.
- **No conflict with known theorems.** Howard-Nazarov-Ryabogin-Zvavitch: bodies of revolution (reported for E³, C¹ radial function). The bodies in Theorem 2 have symmetry group exactly D_N×O(n−3)×{±1}; they are
  *not* bodies of revolution about the x_n-axis, only close to one, and the perturbation is non-axial. (For Theorem 1 alone the proof does not say which modes f contains.) Yaskin: polytopes only. Near the ball: consistent with Prop. 9.1, as the bodies are long.
  Projections (Alexandrov): that problem linearises to a different operator, no conflict.

## 3. What was rederived
- **Sections 1-2.** (1.2); order −γ of the Funk transform; Lemma 2.1; Lemma 2.2 (standard: canonical graph, symbol b(ξ/|ξ|,w), index 0 by homotopy). Prop. 2.3: the new argument is sound. By symmetry of D^jF the factor of highest order can be put
  in the L² slot; all others have order ≤ k/2 and lie in H^{k/2} ⊂ C² since k>n+3; no derivative is lost.
- **Section 3.** dim H_m^{G_N} = 1+⌊m/N⌋ (also N=2 and n=4). Mode 4 has multiplicity 3 for N=2, **2 for N=4**, 1 for N ≥ 6, so N=4 alone would give nothing; the induction handles this correctly: σ_N=1 for all even N gives ∏p_m=1, then
  ∏_{m≥N}p_m^{⌊m/N⌋}=1, then p_N=1 downwards from M, contradicting p_4=−1. (I tried to see numerically whether other modes change sign at the body of Section 4 below; the signs of modes 8 and 12 were not converged, so I have no statement.)
- **Prop. 3.2** (degree argument): as in [GP]; both ends invertible, opposite signs, Lyapunov-Schmidt and Brouwer degree. f≠0 is small in H^k ⊂ C^r, so both bodies are convex with positive curvature, origin-symmetric, and different.
- **Section 4.** (4.1), (4.2), Lemma 4.1 (i)-(iv) including the ODE v²u''−3vu'+(15/4)u=0, the N* duality, Prop. 4.2. Correct.
- **Section 5.** All of (5.3)-(5.14) by hand: exponents of ζ_o, 1+σ², 1−Z_o; δ_0, N_0; (5.8), (5.9); m → θW(√y); the identification of N* with S_0^ε. Correct.
- **Section 6.** Kummer equation, zero-free half plane, Lemma 6.1 (a)-(c), Lemma 6.2, the expansion ζ²P_4 = x²−a_1xu+a_2u², Lemma 6.4 (all three ranges), Lemma 6.5, Lemma 6.6. Correct. The uniform integrability (7.6) follows as claimed
  from 𝔢_2=γ−𝔢 and Lemma 6.5; the error ε log²(1/ε) tends to 0.
- **Section 7.** (7.2)-(7.8). The terms ±θ²G_1G_2 cancel exactly, leaving −εκ²θG_2. The order ε comes from the X-dependence of 1+m(1−X−Y) at y=O(1), (7.5). The corner region contributes O(ε³ log²) to the second row. Correct.
- **Section 8.** Stabiliser of E, maximal radius only at ±e_n, Montgomery-Zippin, normaliser argument (inequivalent irreducible summands; finite normaliser of D_N in O(2)). Correct.
- **Prop. 9.1.** The derivative of V_i has density c·σ_{n−1−i}(κ)⟨x,n⟩, constant at the ball; so DF_i(1)=cR is an isomorphism H^k→H^{k+γ}, and the inverse function theorem gives local injectivity. Correct (n=3 included).

## 4. Independent numerics (own code; double precision; n=4 unless stated)
- **(1.2) confirmed**: the first-order kernel agrees with the direct derivative of the nonlinear functional (2-jets) to 6e-9.
- **Constant G_2** (`g2.py`): second-kind model equation (6.4) by collocation, normalised through its Laplace-side ODE. With the author's W: G_2 = −0.14152, −0.16952, −0.19407, −0.21601, −0.23587 for n=4,...,8: nonzero.
  Predicted lim a²D_θ/θ = 3.140e-3, 3.396e-4, 5.905e-5, 1.3816e-5, 3.973e-6. The odd part (D_1−D_{−1})/2 of the author's own table at a=80 is 3.128e-3, 3.394e-4, 5.904e-5, 1.3815e-5, 3.972e-6: agreement to 0.4% or better.
  (The author's "predicted" column is 0.4-1.2% too small, a truncation error in `model()`; harmless.) No closed form of G_2 was found; it depends on W.
- **Full mode-4 operator, no 2×2 reduction, on the author's family** (`fam4.py`): matrix of R^{-1}T_b, size 40 to 110, signed smallest singular value. At a=6 it is proportional to the author's D_θ within 1%. At a=12 it changes sign at
  **θ = 0.5329** (size 110); the author's 2×2 determinant vanishes at **θ = 0.5330**. This confirms Section 4 and the sign change.
- **A crossing at small elongation** (`cross5.py`): gauge q with q+q'' ∝ 0.015+t^28 and stretching a; the mode-4 operator is singular at a = 1.52940 (sizes 24, 32, 40: 1.529775, 1.529404, 1.529399), second singular value 1.5e-6, clear sign change.
- **A numerical pair in R^4** (`pair4.py`, `pair.txt`): gauges |v|(q(t) ± f), f invariant under O(2)×O(1)×O(1), all even modes 0..12, 434 coefficients, Newton for V_1(K_+∩H)=V_1(K_−∩H), a = 1.5293107828, sup|f| = 7.8e-4.
  | degree cut-off | relative residual on the next finer grid |
  |---|---|
  | 80 | 6e-10 |
  | 96 | 1.3e-10 |
  | 128 | 2.9e-12 (40 random hyperplanes, `offgrid.py`) |

  With the same f and a changed by 0.01 the difference is 5.1e-7. All tested sections have positive curvature.
  `verify_pair.py` is stand-alone and uses only the definition (mean width = mean of the support function, found by maximisation): 
  the mean widths agree to 1.9e-11 or better on 8 random hyperplanes (7 of them to 6e-12; the worst one almost contains the long axis).
  The pair is not congruent: the longest axis fixes x_4, and the sections with x_4=0 have gauges in [1−3.4e-4, 1+7.8e-4] and [1−7.8e-4, 1+3.4e-4].

## 5. Priority (searched 22 December 2026)
No earlier or competing solution found. Searched: web, arXiv API (math.MG listings on central sections and geometric tomography to December 2026), Zenodo and DataCite, hexagonmath.org (site search "geometric tomography": 0 works), Crossref, OpenAlex, zbMATH Open.
- arXiv:2612.32832 (Tao, 20 Dec 2026): inequality (Busemann-Petty) problem for quermassintegrals of sections; no uniqueness statement in the abstract or text search. No overlap.
- Zenodo 24913750 (He, 7 Dec 2026, record since removed by Zenodo; abstract read through OpenAlex): *maximal* section perimeters over all parallel planes in R³ do not determine a body; its bodies are obtained from *odd* perturbations of the ball, so they are not origin-symmetric. Close in topic, no overlap.
- Zenodo 23383408 (Ferudun), 25369771 (Diaz): related to R³ perimeters, no overlap (from titles and the earlier report).
- Ryabogin-Yaskin 2013: non-symmetric counterexamples for all i ≤ k.

## 6. Smaller remarks
1. After Theorem 1 say that the pair there may be congruent.
2. Section 5.1: "(in C^∞)" smooth dependence is all that is true and, with Section 1 above, all that is needed.
3. Correct the "predicted" column of the table in Section 10.
4. The table row "one version of Problem 7.6": see the wording remark in Section 2 above.

## 7. Not checked
Gardner's book; the Howard-Nazarov-Ryabogin-Zvavitch preprint; original texts of Guillemin, Quinto, Fitzpatrick-Pejsachowicz, Montgomery-Zippin (used from general knowledge); MathSciNet; the heuristic remarks of 9.2-9.4 (only the kernel
exponents in 9.2 were checked); full-operator numerics and pairs for n ≥ 5. The numerics are floating point and certify nothing.

## Files
`core4.py` (V_1 of 3-dimensional sections and its derivative), `lin4.py` (mode-m operator), `fam4.py` (author's family; imports `check_sign.py` for W and D), `cross5.py`, `g2.py`, `pair4.py`, `offgrid.py`, `pair.txt`, `pair_128_12.npz` (argument of `offgrid.py`),
`verify_pair.py` (run: `python verify_pair.py 8 60`, about 10 minutes, numpy and scipy).
