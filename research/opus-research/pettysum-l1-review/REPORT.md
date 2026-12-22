# Referee report on `pettysum-l1/PROOF.md`

AI-generated referee report; it is not a human peer review. 22 December 2026.

| Claim | Verdict |
|---|---|
| Theorem 1, 1 ≤ p < 2 | **Correct** |
| Theorem 1, 2 ≤ p ≤ ∞ (any k) | **Correct** |
| Theorem 2 | **Correct** |
| Theorems 3, 4, 5 (thresholds not explicit) | **Correct**: every step of sections 3–6 rederived by hand, no gap found |
| Computation 6 | **Correct as a method; partly rerun.** One documentation fix (section 5) |

No earlier publication of Theorem 1 or Theorem 2 was found; the search has limits (section 6).
The draft's own overall verdict (PARTIAL for the question about all k) is right.

## 1. Theorems 1 and 2, p < 2 (draft sections 1–2)
- **Expansions.** b_l > 0, Σb_l = 1, c_l ≥ 0, Σ_{l≥2}c_l = γ−1: right for β in [1/2,1), γ in (1,2]; absolute convergence on [−1,1]. The first series is used at
  x = φ_j in [−1,1], the second at x = 1−(1−φ_j)^β in [1−2^β, 1], inside [−1,1] because β < 1. The bound b_l ≤ l^{−3/2} and (1) are right.
- **Real structure.** z_{−m} = conj(z_m): one real parameter for a real character, two for a pair, so dimension |S_j| (a_j = 1 is one real character).
  |x_g−x_h|² = (α/2)Σν(m)|χ_m(g)−χ_m(h)|² = α(1−φ(g−h)), |x_g|² = α/2, and α^β = V/n because γβ = 1.
- **(2) and Lemma 1.** f_j ≥ 0 and Σ_m f_j(m) = V_j (value at g = 0). The computation ((n−1)+1)/n = 1 is right.
- **Lemma 2.** The map has values in [0,1/β] because H ≥ 0, respects v_{−m} = v_m, and is continuous at V_j = 0 since 0 ≤ h_j ≤ V_j. A fixed point has the stated property.
- **Lemma 3.** ν = γg−Σc_l g^{*l} is the inversion φ = 1−(1−ĝ)^γ compared coefficient by coefficient. V g^{*l}(m) ≤ max f_j because g is a probability measure. So f_j(m) ≤ (1−β)s
  wherever ν_j(m) = 0. The maximum s is not attained there (else s = 0), so it is attained at y in S_j with v_y > 0, where Σf_i(y) = 1, and s ≤ 1. Complete, including y ≠ 0.
- **Theorem 2 (i).** Where v_m = 0: 1 ≤ H(m) = Σf_j(m) ≤ k(1−β) ≤ 1, so equality holds. k(1−β) ≤ 1 is p ≥ 2−2/k; for k = 2 it is p ≥ 1.
- **Partitions.** The number of odd a_j and ρ(G) have the same parity as n−1. For Z_N with at most one odd entry they are equal, so the sets exist.
- **Theorem 2 (ii), Lemma 4.** n = N−1 = d is even, exactly one size is odd, and a_1−1 = 0 is allowed (S_1 empty, V_1 = 0). ΣV_j ≤ n−1+k(1−β) ≤ n gives the condition
  of Lemma 4. For k = 2 there are at most two odd entries, so all a, b are covered. Smallest case (1,1): n = 2, checked.

## 2. Theorem 1, p ≥ 2: correct
s² ≥ 1/2 > ρ² = (a−1)/(2a), so ζ_j > 0. The p-th power of the distance from q to simplex j is F_j(t_j)+Σt_i^p. F_j' > 0 uses p ≥ 2; F_j → ∞ is Bernoulli with exponent p/2 ≥ 1.
The function is 1/2 at u = 1/2 and > 1 at u = 1. The case p = ∞ is trivial.

## 3. Own numerical check of Theorems 1 and 2
`points.py` (own code; f_j by FFT without the series; real coordinates of the exact dimensions a_j; all pairwise distances): 246 cases, all requested ones among them.
**Largest |distance − 1| = 1.3·10⁻¹⁵.** With p < 2 all weights were positive in all printed cases (minimum 0.716 for (1,40), p = 1).
The author's largest error is 1.1·10⁻⁸, explained there by the stopping tolerance. My first run had 1.6·10⁻⁸ for another reason: where 1−φ_j(g) = 0 exactly, rounding noise under the root gives errors of this size. Setting these entries to 0 removed it; the same may apply to `check_float.py`.

Compared with `pettysum/PROOF.md` (p = 1, two summands, with four computer certificates): same statement, disjoint methods, no conflict. The new proof is shorter, needs no computer and covers all p.

## 4. Sections 3–6
**Section 3 (Proposition 5).** Rederived: the count for (5); consequences (a), (b); the 6-colouring and Bernstein for (Q1); (6), (7) and the coefficient (1−β)² in (8); ⟨𝓛w⟩ = ⟨w⟩+O(δ‖w‖) and the bound 9; the self-map.
- *Order of constants.* C_1 depends on k, s only. R is chosen first (depending on k, s, ε), then n. K may depend on R, which is harmless because δ_n → 0 for fixed R. All constants are uniform in β.
- *Exceptional set.* A vanishing weight on 𝓔 is excluded by case 1 (sum ≤ (1−β)+small) and case 2 (two contributions, saving b_2/3 = β(1−β)/6 from l = 2). The deficit 2β−1+β(1−β)/6 increases
  in β and is 1/24 at β = 1/2. This margin is a fixed number and R is chosen against it, so its size does not matter. The bound 2/3 for l = 2 needs (10) and (b), and both are proved.
- `small_sets.py` (floating, p = 1, sizes such as (2,4,994), (2,2,2,2,2,1990), (1,2,998)): all weights positive, minimum 0.71. The author had not tested small sets.

**Section 4 (Theorem 3).** Correct: 2^{−1/2}·5/4 < 1.

**Section 5 (Theorem 4).**
- *(H4) holds.* Σ_jq_jE_j is off[(I+X)Δ(I+X)−ΣY_j] plus the normalisation. Δ has bounded rank and operator norm O(λ_n), so its HS norm is O(λ_n). The Y_j are boundedly many rank-one terms with one factor
  of norm O(λ_n). The normalisation costs λ_n²√n = log n/√n. The quadratic term is O(λ_n)‖E_j‖_HS with ‖E_j‖_HS = O(1); only this last bound is O(1), and it always comes with a factor λ_n.
- `lemma6.py` builds the B_j literally (own code). The ranks are exactly a_j, and ‖F_0‖_HS = 0.235, 0.163, 0.134, 0.085, 0.056 for d = 121, 241, 481, 961, 1921. The ratio to log n/√n is bounded (0.54 down to 0.33).
- *5.2(iii): the proof does not need the limit 1/2.* Only a positive lower bound independent of n is used, in (v), where the text takes 1/4 for large n. The bound (1/2−o(1)) is nevertheless proved correctly: a² ≤ a/√2+o(1).
- *The numerics agree with the limit 1/2.* For f = 0, v = 1 the operator splits under translations into blocks I minus a matrix of rank k+1, so large n are cheap (`coercive_blocks.py`). Smallest eigenvalue:
  0.411 (n = 801), 0.451 (3001), 0.472 (10001), 0.488 (100001), 0.496 (1000001). The defect is about 1.0·√(log n/n), the predicted rate. The value 0.41 at 801 is no warning sign.
- Also rederived: (12), the linearisation (13), (14), R_g² = R_g−zzᵀ+o(1), the claim on M_ij, the Gram matrix in (iv), and the final Brouwer step.

**Section 6 (Theorem 5).** The case split is complete, and a_3 ≥ 0.49d and u' ≤ 0 are right. `check_constants.py` was rerun: TRUE, maximum 0.97202; its balls cover [1/2,1].

## 5. Computation 6
- `certify_triples.py`, read in full: right equations and right group pairing. The Krawczyk test is strict inclusion with the Jacobian over the whole box; t > 0 is tested on the box, and the inequality for the extra point or pair is tested in balls.
  NaN balls fail the comparisons.
- `certify_general.py`, read in full: right derivatives, a correct sup-norm Krawczyk test on a square subsystem containing all N(N−1)/2 equations, and distances kept away from 0.
- Rerun: all triples with d ≤ 20 (234 certified; (1,1,3), (3,3,3), (3,5,5) left to the second script, as logged), (10,20,30), (1,1,70), (23,24,25), and `general` for (1,1,3), (3,3,3), (7,7,7), (9,9,11). The number 10578 is right.
- **Fix needed (documentation).** (9,9,11) and (11,21,21) fail in `certify_triples.log` and do not appear in `certify_general.log`: `certify_general.py` skips without a message any triple that the first method certifies on
  the second try. The text says so, but no log records it. I certified both; the script should print these cases.
- **Suggestion.** The 15 open triples with 57 < d ≤ 72 look like a limit of the search only. Newton's method from the Lemma 6 configuration converged in 4 steps to d+1 points (error below 10⁻¹⁵, floating point, not a certificate)
  for the four I tried: (15,23,23), (19,21,21), (23,23,23), (15,27,27). This start could be fed to the Krawczyk test in `certify_general.py`.

## 6. Priority
- **Lin, arXiv:1811.04783** (Beitr. Algebra Geom. 2020), read in full; only p = 1, two summands. Proved: a = 1; a = b; b ≡ 0, 1, a (mod a+1); all pairs satisfying inequality (1); b ≥ a²+a; all a ≤ 27 (inequality checked by computer). First open: (28,40), (29,39).
- **Swanepoel, arXiv:1702.00066, section 3**, read: Karasev's question for E^a ⊕_1 E^b is stated as open beyond Lin's cases.
- **Chalmers, Zenodo 23565543** (record and README): subspaces of L_p, 2 ≤ p ≤ 4. This contains Theorem 1 for 2 ≤ p ≤ 4, since Euclidean spaces embed in L_p; the draft says so. **Zenodo 23683864** (record only) and **Yang, arXiv:2610.39967** (abstract, introduction): dimension 5, all norms.
  These give every case with d = 5, for any p.
- Kobos, arXiv:1305.6288: permutation-invariant and Musielak–Orlicz norms and hyperplanes of l_∞, not sums of Euclidean spaces. arXiv:2009.12512 was seen only as a search hit.
- Searched: web, arXiv, Zenodo, OpenAlex (no work citing Lin is listed), Crossref (one of four queries failed), zbMATH Open, and hexagonmath.org through a site-restricted web search. **Neither Theorem 1 for p < 2 with all a, b, nor for p > 4, nor Theorem 2 was found.**
  The p ≥ 2 construction is short enough that it may be known without a findable statement.
- Not reached: preprints.org 202610.2426 (Petty in L_p, 2 ≤ p ≤ 4; bot-protection page, not retried). Not searched: MathSciNet, Google Scholar.

## 7. Not checked
- The full run of `certify_triples.py 72` and most of `certify_general.log` were not repeated, and there is no independent certificate for Computation 6.
- `check_float.py` was only skimmed and not run; `check_coercive.py` was read but not run.
- Theorems 3–5 were checked by hand only. The numerical tests above are evidence for single steps, and no value of D(k), D'(c), D_3 was extracted.
- `pettysum-multi` was not reviewed (the draft does not use it).

## 8. Presentation (optional)
- "Proposition 5", "Theorem 5" and "section 5" are easily confused, and the equation numbers jump from (15) to (20).
- In 3.4, say explicitly that K, and so δ_n, may depend on R.
- In 5.2(iii), say that only a positive lower bound is needed.

## Files
Run with the shared Python (numpy, scipy): `points.py`, `small_sets.py`, `coercive_blocks.py`, `lemma6.py`. All are floating point and are evidence, not proof.
