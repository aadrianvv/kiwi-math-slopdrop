# Referee report: "Convex bodies with directly congruent planar projections" (`../congruentproj/PROOF.md`)

*AI-generated internal review, not a substitute for expert peer review.*

## Verdict

**Mathematics: correct.** I rederived every step of Sections 1-8 by hand and found no gap. Only the optional wording changes in section 4 are suggested.

**Priority: Theorem 1 is not new.** The same theorem, for all n >= 3 and with no extra hypotheses, was posted earlier:
Yiheng Fang, *Determining convex bodies from directly congruent planar shadows*, Theorem 1 and Corollary 1.
Zenodo record [24591325](https://zenodo.org/record/24591325) was created 27 November 2026, and
[hexagon 2612.00158v1](https://hexagonmath.org/2612.00158v1) is dated 2 December 2026.
"SOLVED" must become "independent second proof", with Fang cited. PROOF.md and STATUS.md do not mention this paper.

## 1. Statement

- Gardner's update, Version 3.0 (14 September 2026), Problem 3.2, p. 8, lists as open, attributed to Ryabogin: "Suppose that K1 and K2 are
  convex bodies in E3 such that K1|S is directly congruent to K2|S, for all S in G(3,2). Is K1 a translate of ±K2? Here, directly congruent
  means equal up to a direct rigid motion." PROOF.md quotes this correctly.
- Theorem 1 is this question, not an easier variant. The rotation is in SO(S) and depends on S arbitrarily, with no continuity assumed.
  Translations are allowed, and there is no symmetry or smoothness hypothesis.
- Myroshnychenko (arXiv:1611.09759), Problem 1, is the direct version for general k. His Theorems 1.1 (Golubyatnikov) and 1.2 assume no direct
  symmetries, and he writes that it "remains unclear" whether 1.2 holds without that. Theorem 2 answers this, since C^2 is contained in C^{1,1}.
- Ryabogin's theorem for continuous functions has rotations about o and no translations, so it does not cover the question.
- Zhang (arXiv:1711.10445), Theorem 1.5, gives for n >= 4 bodies with SO(n-1)-congruent central hyperplane *sections*. The transfer to projections
  of polars is valid: rotations about o commute with polarity, and K = L = E = -E on an open set of directions rules out translates of ± each other.
  I checked the statement and the case structure, not Zhang's lemmas.
- I did not have the text of Gardner's book or Golubyatnikov's monograph. Their statements were checked through the update and Myroshnychenko's paper.

## 2. Step-by-step check

| Step | Result |
|---|---|
| Lemma 1, weights, commutator (2) | Correct. Both sides equal -(1/2π)∫(∇f·u)e^{-i(m-1)t}dt. Confirmed by my own finite-difference code. |
| Angle set A(u), U | Correct. The graph of A is closed, so {0 ∈ A} and {π ∈ A} are closed and U is open. A(-u) = -A(u). Multi-valued A(u) is allowed, and no measurable or continuous choice is assumed. |
| Lemma 2 (even modes vanish on U) | Correct. It needs only continuity of f, because the relations are used as distributions on the open set O. |
| Regularity (R) | **Proved, not assumed.** Constant even part gives h_K(x)+h_K(-x) = 2c\|x\| on an open cone, so h_K is locally both semiconvex and semiconcave, hence C^{1,1}. This is applied only on W, the union of the circles u^⊥ with u in U. |
| Lemma 3, equations (5), (6) | Correct. All indices used are >= 3, so the uncontrolled first modes never enter. |
| Lemma 4(a) | Correct. Finitely many closed sets cover a disc, so the union of their interiors is dense. |
| Lemma 4(b), recursion (7) | Correct. Rederived by hand and tested on random jets (error 1e-12). First derivatives are Lipschitz, so (2) holds a.e. |
| Lemma 4(c), E = B = 0 | Correct. I rederived E_+ = -sin α D_+D_+y, the formula for B, Δy+2y = 2b, the first integral, and the polynomial by^3+3by+A+1-b^2. Constant y is treated separately and correctly. |
| Lemma 4(d), (e) | Correct. \|λ1λ2\| = 1 and ℓ² leave at most one decaying root. Relation (8) is a closed condition, so it passes from a dense set to all of U and to its closure. |
| Lemma 5 | Correct. The logarithmic derivatives of k5 and k7 are in ratio 5:7 in both directions, so k5^7/k7^5 = k3²/μ³ is locally constant. The first-zero argument along a segment is sound. |
| Lemma 6 | Correct. In (9), \|1-e^{2iα}\| = 2\|sin α\| and \|D_±α\| = \|∇α\|, so ln\|tan(α/2)\| has bounded derivative and α cannot reach 0 or π. The bound uses only Lip(f). |
| "Boundary points of U are disc directions" | Correct. Exceptional means all modes with \|m\| >= 2 vanish for f and g, so both projections are discs. |
| Proposition 1, Case 1 (U0 = -U0) | Correct. A continuous odd angle on a connected set would have to lie in both open half circles. |
| Proposition 1, Case 2 (U0 ∩ -U0 empty) | Correct. "Every great circle through U0 meets ∂U0" is false for general open sets. It is used only here, where u ∈ U0 and -u ∉ U0 makes it true. The case where ∂U0 lies in a great circle forces an open hemisphere and is handled correctly. |
| Section 7 (all angles 0 or π) | Correct. This is where a bare covering argument would fail. The proof shows that if both sets are proper, their intersection E meets every great circle through a point of V_-, and Lemma 7 then puts that point in E. The cases where E is empty or lies in a great circle are covered. It agrees with Myroshnychenko's Theorem 1.3. |
| Section 8 (n >= 4) | Correct. S1 ∩ S2 = {0} is forced, and the diagonal plane S' contradicts (11). |

## 3. Attempts to break it

`check_numeric.py` (own code, floating point, about 75 s) tests the following.

- **A, B.** Lemma 1, weights, commutator, recursion (7), and the formulas for E_+ and B. All hold to rounding or difference error.
- **C.** Cubic odd parts, including xyz, whose projections all have 3-fold symmetry, with free angles at 150 normals. All 55 starts converge to g = ±f.
- **D.** Odd parts of degree <= 3, 5, 7, using only |G_m| = |F_m|, which is weaker than the hypothesis. 351 of 360 starts reach residual 0, all at g = ±f. The other 9 stop at nonzero residual.
- An earlier free-angle search in degree 5 stayed at nonzero local minima in all 40 starts. That test was inconclusive, so it was replaced by D.

By hand I also considered:

- **Constant width bodies.** This is the case Lemma 2 reduces to. No escape was found.
- **Bodies equal to a ball in large regions.** These have a large exceptional set, which the proof allows.
- **Two separated odd perturbations, one with its sign flipped.** Circles through both violate the hypothesis, as Section 7 predicts.
- **Polytopes.** The even part is not constant on any open set of circles, so U is empty. This agrees with Myroshnychenko-Ryabogin.

The author's `verify_identities.py` reruns with the stated output.

**Extra consistency check.** Type II components cannot exist at all, by a purely local argument. If only modes ±1 and ±3 occur on U0, then
r = D_+F_1 is real, and D_-r = D_+²F_3 - 2F_1 gives D_+³F_3 = Δr + 2r, which is real. The same holds for G_3 = ρF_3 with ρ constant and
not real, so D_+³F_3 = 0. Since D_-F_3 = 0, (2) gives D_-D_+³F_3 = -12 D_+²F_3, D_-D_+²F_3 = -10 D_+F_3 and D_-D_+F_3 = -6F_3, so F_3 = 0.
This contradicts k_3 ≠ 0. The proof does not need this remark, but it would shorten it.

## 4. Changes requested

1. **Required:** state the priority of Fang's paper in PROOF.md and STATUS.md, and drop any claim to be the first solution.
2. Optional: in Lemmas 5 and 6, say that the discs are geodesically convex, so segments stay inside.
3. Optional: in Section 7, say explicitly that E may be empty and that this falls under the great-circle case.
4. Optional: replace the type II discussion by the local argument above.
5. Optional: cite Myroshnychenko-Ryabogin-Saroglou (arXiv:2609.27192) on 3-fold symmetric projections.

## 5. Priority details

- Fang's text is marked "Primarily AI-generated" with human understanding "some parts". I read its proof of Theorem 1 but did **not** referee it.
- The two proofs overlap in the mode-shift identity, the reduction to constant even part, and the antipodal angle argument. They then differ. Fang shows a
  neighbouring mode has isolated zeros (Bers-Nirenberg factorization), continues the angle to one C^1 branch, and uses an irrational-angle
  argument. PROOF.md uses the three-term recursion, geometric modes, the invariant k5^7/k7^5 and exceptional boundary points, and is more elementary.
- **What may still be new:** the method, and Theorem 2 (functions in C^{1,1}, no symmetry hypothesis), which Fang does not state. The margin is thin:
  as far as I can see, Fang uses convexity only to get C^1 regularity, so his argument, if right, would give a C^1 functional version.
- I found no other solution, and none before 27 November 2026. I used web searches, Gardner's update and the Hexagon listing. My arXiv API queries returned
  nothing usable, so arXiv was covered only through web search.

## 6. Not checked

- Correctness of Fang's paper, and Zhang's lemmas.
- The original text of Gardner's book and of Golubyatnikov's work.
- No formal (machine-checked) proof was attempted. The numerics are floating point and only exploratory.
