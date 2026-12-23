# Referee report on `ryz9/PROOF.md` (Ryabogin–Yaskin–Zvavitch, Question 9)

*AI-generated referee report, 23 December 2026. Not peer reviewed by a human.*

## Verdicts
* **Theorem 1 (n = 2, i = 1, equal strip perimeters, K ≠ L): CORRECT.** No gap found, no repair needed.
* **Theorem 2 (n = i = 2, partial uniqueness): CORRECT.**
* **Proposition 3 (n = i = 3, multiplier at the ball): CORRECT.**

**What Theorem 1 answers.** Question 9 as printed asks one thing for all n and all i ∈ {1,…,n}. A counterexample for
(n, i) = (2, 1) makes that general statement false. It does not answer the cases i = n (volume/area) or any i with n ≥ 3.
The accurate headline is "negative answer for n = 2, i = 1", not "Question 9 is solved".

All numerics below are floating point: evidence, not proof. The verdicts rest on the hand check.

## 1. Source and reading
Survey, Section 6 "Slabs", copied from the PDF text:

> Let t > 0 and ξ ∈ S^{n−1}. The slab of width 2t in the direction of ξ is defined by S_t(ξ) = {x ∈ Rⁿ : |⟨x, ξ⟩| ≤ t}.
> Slabs can be thought of as "thick" sections. In [29] the following problem was suggested.
> **Question 9.** Let K and L be origin-symmetric convex bodies in Rⁿ that contain the Euclidean ball of radius t in their
> interiors. Suppose that for some i (1 ≤ i ≤ n) V_i(K ∩ S_t(ξ)) = V_i(L ∩ S_t(ξ)), ∀ξ ∈ S^{n−1}. Is it true that K = L?
> Note that without the symmetry assumption this question has a negative answer; see [29].

* No restriction on n or i is stated, so (2, 1) is allowed. (The case n = 1 is trivially false and plainly not intended.)
* arXiv:1201.0544, Question 2.6, is the same text. It is introduced with "various problems related to volumes of slabs", but
  the question is asked for "some i (1 ≤ i ≤ n)". Theorem 2.7 there gives non-symmetric counterexamples for all i at once.
* Both papers define V_i by Steiner's formula and state that V_{n−1} is half the surface area. For n = 2, V₁ is half the full
  perimeter. The perimeter of K ∩ S_t(ξ) includes the two chords, as in Lemma 1.1.
* arXiv:2603.00002 restates only the volume case, as Conjecture 2 (n ≥ 2). It credits Yaskin–Yaskina with the volume case for
  polytopes. On *perimeters* of slabs of polygons it says that the question "eludes us". Theorem 1 does not concern polygons.
* I found no statement of the smooth planar case i = 1 in either direction.

## 2. Section 1 and Lemma 1.1 — correct
Rederived. With n′ = v, v′ = −n: p₊′ = (1+ℓ₊′)v − ℓ₊n and p₋′ = (1−ℓ₋′)v + ℓ₋n. So 𝓛′ = P(ℓ₊,ℓ₊′) − P(ℓ₋,−ℓ₋′), and
subtracting ℓ₊′ + ℓ₋′ gives (1.2). The convexity condition (1.1) is q + q″ > 0 for q = cos Ψ.
`ref_lemma11.py` (geometry only, difference quotients): the error of (1.2) is at most 5.5e-11 on an ellipse and 2.9e-10 on a
non-symmetric smooth curve.

## 3. Section 2, the reduction — correct
* Ψ₀ satisfies (1.1). S₀ = id + 2e₀₊ fixes 0 (multiplier > 1) and a (multiplier λ < 1) and has no other fixed point in J.
* Each boundary point is the + end of the line x = Θ − e(Θ) and the − end of the line S(x) = Θ + e(Θ). Each line gives one
  equation, joining the arc of one block to the next block. Modulo σ the lines in J form one ordered chain from 0 to a.
  **So nothing is over-determined.** For lines in [a, σ] both ends lie on unmodified arcs.
* D[e₀+α] = D[e₀] makes E_K − E_{M₀} constant, so per(K ∩ S) = c − 2E_{M₀}. This is π/8-periodic because M₀ is. That is
  why derivatives suffice: K is compared with its own rotation, so no separate normalisation is needed.
* K is origin symmetric because π = 4σ. It contains the disc because r = 1/cos Ψ > 1.
* L ≠ K because α is non-zero somewhere on (0, a) and zero on [a, σ].
* Perimeter is homogeneous, so one ratio t/radius suffices and scaling gives every t > 0.

## 4. Lemma 3.1 — correct
Identities (i) and (ii) were re-expanded by hand and hold to 1e-41 numerically. For (iii), w < λ² is equivalent to
sin β₊(1+cos β₊) < sin β₋(1+cos β₋), and g′ = (2cos β − 1)(cos β + 1) < 0 on (π/3, π/2). My values at ε = 1/1000:
λ = 0.9685039, m = −0.1075343, β₊ = 69.712°, β₋ = 65.288°, w = 0.9197932, λ² = 0.9379999, κ = 2.61248.

## 5. Lemma 3.2 — correct (the step I attacked hardest)
* **Existence, uniqueness, smoothness.** On each block the equation is the regular ODE (3.1) with known data. u equals u₀ near
  x₁ because the data have compact support in the open block, so u is C² across x₁, and across later z_k by ODE uniqueness.
* **Conserved quantity (3.3): exact for the nonlinear equation.** P(u,u′)(x) = S′(x)·P(v,−v′)(S(x)) is the algebra of
  Lemma 3.1(i) for arbitrary values. It gives I′ = Φ(u,u′) − Φ(v,−v′) = G.
* **Why (3.2) is needed and sufficient.** I(x₁) − I₀(x₁) equals exactly the length defect of D₀, because u = u₀ and v = v₀ at x₁.
  A non-zero defect would leave a constant in A(x′) = −wA(x) + const, and A would not tend to 0. With zero defect the
  constant vanishes for all later blocks.
* **Estimates (a)–(e).** All rederived: B ≈ λ⁻¹A, B′ ≈ λ⁻²A′, B″ ≈ λ⁻³A″; A′(x′) ≈ −W B′, A″(x′) ≈ −W B″; and
  (1−c₊)A(x′) = −((1−c₋)/λ)A(x) + O(dN). The quadratic error in (e) is d(N/d)² ≤ dN, which uses exactly the hypothesis N ≤ d².
* **The induction closes.** The constants depend only on M₀. N⁺/(d⁺)² ≤ θN/d² with θ < 1 fixed, and N⁺ ≤ (d⁺)² passes on.
  It starts after a fixed number of steps by continuity as η → 0. Hence A, A′, A″ → 0 at a, and α is C² there.

## 6. Section 4 — correct
* **Reflection.** ě₊(x) = e₋(a−x) and ě₋(x) = e₊(a−x), so D[ě](x) = −D[e](a−x). The data, block and length condition transform as stated.
* **Gluing.** The forward part solves the lines [x₁, a] over [ϑ₀, a], the backward part the lines [0, x₁] over [0, ϑ₁]. They
  share only D₀, where both equal the data. The 2-jets of α vanish at 0 and a, so extension by 0 is C².
* **4.4.** On x = 0 the arc contains three modified arcs, which gives (4.1) with the constant 2Λ. The proof that K_η and K_η′ are not
  congruent is right: the 16 minimum directions force g into the symmetry group of M₀, and every case is excluded.
* Remark 4.1 (condition 2/3 < j/N < 1) is consistent with κ > 2.

## 7. Independent numerics (`ref_pair.py`, `ref_pair.out`)
Own method: 80-bit arithmetic; all blocks pulled back to the first one; Chebyshev collocation; the curve rebuilt from positions
only; strip perimeters by root finding and Gauss quadrature in 130 directions. "Spread" is max − min of per(K∩S) − per(M₀∩S).

| N, j, frequency, ε | sup\|ρ_K − ρ_{M₀}\| | spread | control, not propagated | κ | convex where tested |
|---|---|---|---|---|---|
| 4, 3, 16, 0.001 (the paper's M₀) | 2.2e-8 | 1.5e-17 | 5.8e-8 | 2.612 | yes |
| 4, 3, 8, 0.005 | 5.6e-7 | 1.0e-17 | 1.5e-6 | 2.609 | yes |
| 4, 3, 8, 0.005 | 5.6e-6 | 1.2e-17 | 1.2e-5 | 2.609 | no |
| 2, 1, 8, 0.02 | 6.5e-5 | 3.5e-18 | 9.2e-5 | 1.408 | no |
| 2, 1, 4, 0.04 | 1.5e-3 | 8.2e-17 | 1.2e-3 | 1.408 | no |

* **The equality is an exact nonlinear identity, not an O(η²) effect:** at size 1.5e-3 the spread is still 8e-17.
* The large cases are not convex bodies. They test the identity, which needs only |Ψ′| < 1. A convex example this large is not
  available from this M₀, because the blocks are only about 2ε wide.
* K against its rotation, for the paper's M₀: 9.3e-16. The code gives 9.2e-16 for M₀ itself, where the true value is 0, so this is
  the floor of the code. For the case 2, 1, 8 it is 2.8e-17.
* The mean of per(K∩S) − per(M₀∩S) equals 2Λ to 2.3e-18 or better, which confirms (4.1).
* Fitted decay exponents of α, α′, α″ for the paper's M₀: 2.58, 1.60, 0.61 (predicted 2.61, 1.61, 0.61).
* Convexity was measured only at distance > a/60 from the periodic orbits; closer in, double differentiation is noise.
* One run (4, 3, 8, 0.005 with η = 5e-5) stopped: no length-preserving bump of that size was found. This is outside "η small".

## 8. Theorem 2 and Proposition 3 — correct
* **Theorem 2.** C′ = ½(ℓ₊² − ℓ₋²) and ℓ₋(S x) = ℓ₊(x) (both 5e-41 on an ellipse). Checked: Z ≠ ∅, invariance of Z both ways, and that the
  images of a gap are disjoint when the rotation number is irrational. The shear f maps the region over I exactly onto the region over
  S(I), preserving area. The disc case follows from continuity of the rotation number 2arctan√g/π.
* **Proposition 3.** Funk–Hecke and the Legendre equation give the multiplier; finite differences of the true slab volume agree to about
  2e-9. The factorisation F_m = (T−7)B, v(c_j) = (s₃(2j+1)−1)/2 and all residues mod 9 were recomputed by hand (B ≡ 3 mod 9 for
  m ≡ 1 mod 3). An exact computation with a different recurrence finds only k = 4 among even k ≤ 1500.

## 9. Priority
No earlier answer to the planar case i = 1 was found, in either direction.
* OpenAlex: all 7 works listed as citing arXiv:1201.0544 and all 8 citing Yaskin–Yaskina, by title.
* Keyword search of the full texts of arXiv:2605.00299, 2609.10257, 2610.10229 and the Alfonseca–Nazarov–Ryabogin–Yaskin survey
  for slab / thick / perimeter: nothing on this question. Three web searches and one Crossref query: nothing.
* Yaskin–Yaskina: only a search engine's summary of the abstract was seen. It speaks of volumes, not perimeters.

## 10. Optional edits (none affects correctness)
1. Open the verdict with "negative for n = 2, i = 1; all other cases open". The current first sentence can be read as more.
2. In 4.1, say that Θ = x + e₊(x) is increasing because e₊′ is close to e₀₊′ > −1.
3. arXiv:2603.00002 now has a journal version, doi 10.4153/s0008439526102355.

## 11. Not checked
* The full text of Yaskin–Yaskina (paywalled); zbMATH (its API returned no usable answer); MathSciNet; one Crossref query failed; several
  arXiv author searches (Yaskin, Myroshnychenko) returned nothing usable.
* Section 7 of PROOF.md (heuristic) and its two references arXiv:2612.32525 and hexagonmath 2610.00629.
* The author's scripts were read, not rerun. No explicit non-congruent pair was computed; 4.4 was checked by hand, plus (4.1).
* No interval arithmetic or formal proof.

## Files
`ref_lemma11.py/.out`, `ref_pair.py/.out`, `ref_prop3_thm2.py/.out`. Run with the swarm venv python; `ref_pair.py N j f eps eta [n]`.
