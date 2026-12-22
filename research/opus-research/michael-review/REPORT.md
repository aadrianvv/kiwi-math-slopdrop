# Referee report: Michael's nowhere-zero selection problem (Question 3.2 / Problem 395)

*AI-generated referee report. Not itself peer reviewed.* Date: 22 December 2026. Refereed: `../michael/PROOF.md`, `STATUS.md`, `check.py`.

## Verdicts

| Claim | Verdict |
|---|---|
| Theorem A (deficiency 0 or 1) | **Correct.** No gap found. |
| Corollary (deficiencies 1 and 2) | **Correct.** |
| Theorem B (constant deficiency k, separable Y, any paracompact Hausdorff X) | **Correct.** No gap found. |
| Proposition C (nonseparable Hilbert Y, separable metrizable X, deficiency ≤ 1) | **Correct.** No gap found. |
| Does Theorem A answer a clause of the printed problem? | **Yes**, the parenthetical "(or of finite deficiency)" read literally. **No** for the main clause "deficiency one", nor for one fixed finite deficiency. |
| Priority | **Fix needed.** A 1998 monograph asserts that a counterexample for finite-codimension values was already known (section 4). I think that sentence is a misstatement, but I could not read the paper it cites. The draft must discuss it. |

## 1. The printed question

Checked against the scan of Michael's chapter (pp. 275–276) and Gutev's Question 32 (arXiv version, p. 37).

* The quotation in PROOF.md is accurate, as are the page number, the conjecture ("my conjecture is that all three answers are negative")
  and Remark 3.5 (open even for compact metric X). Gutev writes F(E) for F_c(E); this changes nothing.
* **Reading.** "With each φ(x) a linear subspace of deficiency one (or of finite deficiency)" is a condition on each φ(x) separately, so the
  deficiency may depend on x. Deficiency 0 is finite, and a reader who objects to it is answered by the Corollary. If instead one fixed
  finite number is meant, Theorem A says nothing and Theorem B gives YES for separable Y.
* **Michael's remarks that PROOF.md omits and should state:**
  * 3.6: the answer is yes if dim X < ∞.
  * 3.7: the answer is no if the φ(x) are only infinite-dimensional closed linear subspaces, by examples of Dranishnikov (1988) and
    Toruńczyk–West (1989). So nowhere-zero selections were known to fail for l.s.c. fields of infinite-dimensional subspaces. What
    is new in Theorem A is the finite deficiency.
  * 3.8: yes if the unit-ball sections vary continuously in the Hausdorff metric.
  * 3.9: a "yes" would give a weak*-to-norm continuous f on B*∖{0} with u(f(u)) = 0. For separable B this follows from Theorem B.
* Theorem B contradicts Michael's conjecture in the deficiency-one case for separable Y. That is arguably the more surprising half of
  the work, and the draft should say so.

**No trivial counterexample.** The finite-dimensional obstruction does not transfer. If φ(x) = ker(u_x∘P) with P: Y → R^N of finite rank, any
nonzero vector of ker P is a constant nowhere-zero selection. More generally Remark 3.6 (dim X < ∞) and Gutev's Corollary 6.18 (paracompact
C-spaces) give nowhere-zero selections whenever the values are infinite-dimensional, whatever the deficiency. So X cannot be a C-space, and
gluing finite-dimensional examples together (for instance a one-point compactification of a sequence of balls) cannot work.
The classical easy example, φ(x) = Q − x on the Hilbert cube Q (Michael 1988, Example 10.2), has convex but not linear values.

## 2. Theorem A, rederived

* **X.** The l_1 ball is closed in [−1,1]^N (partial sums), so X is compact metrizable, hence paracompact. Values are Y or kernels of nonzero bounded functionals, so they are closed.
* **Definition of l.s.c.** It is Michael's ({φ ∩ V ≠ ∅} open). The sequential reduction is valid because X is metrizable.
* **Lower semicontinuity.** Let y^n → y with y^n active and u_n the functionals. Since |y^n_j| ≤ ‖u_n‖2^{-j} and Σ2^{-j} = 1, ‖u_n‖ ≥ 1. Pass to a
  subsequence with ‖u_n‖ → R in [1,∞].
  * R < ∞: |y^n_j| ≤ (R+1)2^{-j} is a summable bound, so no l_1-mass escapes, ‖y‖_1 = 1, and u_n → u pointwise with u(e_j) = 2^j y_j. So y is active
    and |u_n(v)|/‖u_n‖ → |u_y(v)|/R = 0 for v in ker u_y.
  * R = ∞: u_n/‖u_n‖ tends to 0 on each e_j, and so weak*. Every v in Y is a limit of points of φ(y^n).

  By type of limit point: if ‖y‖_1 < 1, or if ‖y‖_1 = 1 and y is not active, the first case is impossible, so R = ∞ and the full space Y is allowed. If y is active, both
  cases can occur and both are covered. Inactive y^n are trivial. The weights enter only through Σ1/C_j < ∞, which excludes escape of mass with bounded ‖u_n‖.
* **No nowhere-zero selection.** Only the coordinates g_j = e_j*(f) for j ≤ N are used. f(y) need not lie in the finite span. For y in the
  boundary of the N-dimensional l_1 ball, u_y = Σ_{j≤N} C_j y_j e_j* exactly, so f(y) ∈ ker u_y is exactly ⟨g(y),Cy⟩ = 0. Compactness gives one N for which g has no
  zero on all of X, because e_j* separate points. On the boundary (1−t)g + tCy ≠ 0 by orthogonality, so g has the degree of C, which is 1, while g extends without zeros over the
  ball and has degree 0. Correct, including N = 1, where the boundary is {±1} and g(±1) = 0 at once.
* **General separable Y.** A Markushevich basis normalised by ‖e_j‖ = 1 is all that is used. No bound on ‖e_j*‖ is needed: the e_j* are only required to be continuous.
* **Corollary.** A hyperplane Y_0 of Y is again separable and infinite-dimensional, deficiencies rise by one, and l.s.c. passes to Y. Correct.
* Remarks 1–3 are correct. In Remark 3, {active, ‖u_y‖ ≤ M} is closed by the case R < ∞, and {‖y‖_1 < 1} is dense.
* `check.py` runs and gives the stated output. It is only an illustration.

## 3. Theorem B and Proposition C, rederived

**Theorem B.**
* The charts F(V,m) are closed because x ↦ d(v,H_x) is u.s.c. There are countably many, and they cover X. This is the only use of separability of Y.
* On a chart Y = V ⊕ H_x uses deficiency exactly k. The identities P_{x'}P_x = P_x and (I−Q)J_x = I on W, J_x(I−Q) = I on H_x hold. ‖P_x‖ ≤ m and strong continuity give joint continuity of J.
* Step 2: D is proper by Baire, a(x) ∈ D because the partition of unity is locally finite, and w ∉ D, so a(x)+w ≠ 0. ‖g−s‖ ≤ (3/2)τc = 3η/8 < η/2. Ψ is l.s.c. at points off F,
  and at points of F approached from inside and from outside F. F is closed in a paracompact Hausdorff space, so it is paracompact.
* Step 3: Tietze is applied to an unbounded continuous real function on a closed set, which is valid in a normal space. The later changes on F_i total at most ‖f_i‖/2. The limit stays in H_x because H_x is closed.
* No measurable choice occurs. Everything is done with partitions of unity and Michael's theorem.

**Proposition C.**
* ‖U_x‖ = 1/d(y,φ(x)) and weak continuity of x ↦ U_x on K(y,m) are right. Hereditary Lindelöfness gives the countable set D(y,m).
* After closing off, the restriction of U_x to Y_0 has full norm, which in a Hilbert space forces u_x ∈ Y_0. So u_x ∈ Y_0 or u_x ⊥ Y_0.
* f_0 equals e_1 on B_0 and e_0 on B_1, and d(f_0(x),φ(x)) ≤ 1/4 elsewhere by convexity. ‖f‖ ≥ 1/√2 − 1/2 > 0.
* The proof uses separable metrizability of X (hereditary Lindelöf), nonseparability of Y (for e_1) and the Hilbert structure (the dichotomy). The draft claims no more than that.

## 4. Priority

**A printed claim that must be addressed.** D. Repovš and P. V. Semenov, *Continuous Selections of Multivalued Mappings* (Kluwer 1998), p. 208
([PDF](https://repovs.fmf.uni-lj.si/files/2022/09/Continuous-Selections-of-Multivalued-Mappings-1998.pdf)), says:

> "Michael posed a problem in [275] of 0-avoiding selection of a lower semicontinuous mapping F: X → Y with values being finite codimension
> subspaces of Y. Dranišnikov [105] gave a counterexample (see Applications, §5.5)."

[275] is Michael's 1990 chapter. [105] is A. N. Dranishnikov, *A fibration that does not accept two disjoint many-valued sections*, Topology Appl. 35 (1990), 71–73.
Taken at face value this is prior art for the clause answered by Theorem A. I believe it is a misstatement of Remark 3.7 ("infinite-dimensional" became "finite codimension"):

1. The place it points to, §5.5, contains only Theorem (5.36): for the product of the coverings S^{2^n} → RP^{2^n}, P(f)^{-1} has no two disjoint selections. No subspace of finite codimension appears.
2. Michael (3.7) uses Dranishnikov's 1988 example of this kind only for infinite-dimensional subspaces, and in the same chapter lists finite deficiency as open.
3. Gutev (2020, pp. 36–37) cites both Dranishnikov papers, credits the example only with the infinite-dimensional case, and restates the finite-deficiency question as open.
4. The zbMATH review of [105] (Zbl 0715.54006) describes a negative answer to a question of Bula on open maps with infinite fibres, and mentions no linear subspaces.
5. For one fixed finite codimension and separable Y, the printed claim is false by Theorem B.

This is strong but indirect evidence. **I could not read [105]** (ScienceDirect returned 403), so I cannot exclude that it contains a remark on finite codimension.
Someone with library access should read its three pages before Theorem A is announced as new.

**Searches.** Nothing else found that settles either clause.
* Read or text-searched: Michael 1990; Gutev 2020, §6.5; Repovš–Semenov 1998 (the passages above), their 1994 Uspekhi survey and their survey arXiv:1401.2257 (2014).
  Besides Michael and Gutev, only the 1998 book was found to mention the finite-codimension question (the others were searched by keyword, not read through).
* Titles of the 22 works citing Michael 1988 and the 9 citing Dranishnikov 1988 in OpenAlex.
* Word searches: web, arXiv, OpenAlex, zbMATH Open, Crossref, Zenodo, hexagonmath.org. On hexagonmath.org "Michael selection", "continuous selection" and "nowhere-zero selection" gave 0 hits; the search box was confirmed to work.
  Zenodo's results were irrelevant, so that check is weak.
* topologybyexample.com still lists the codimension-one form as open.
* An empty search does not prove novelty. I did not find Theorem B in print either, but its proof uses only standard tools, so a specialist should be asked.

## 5. Changes requested

1. Quote and discuss the Repovš–Semenov sentence. In STATUS.md, "No earlier solution found" and "Not read: Repovš–Semenov's book" must be changed.
2. State Michael's Remarks 3.6 and 3.7 next to the question, so that the reader sees exactly what Theorem A adds.
3. In the verdict, say "finite deficiency, allowed to vary with x". A bare "finite deficiency: NO" could be read as contradicting Theorem B.
4. Say that the problem's main clause stays open for nonseparable Y, and that for separable Y the answer (YES) is opposite to Michael's conjecture.

None of these affects a proof.

## 6. Not checked

* Dranishnikov 1988 and 1990, Toruńczyk–West 1989 and Michael 1988 in the original; Dobrowolski–van Mill; the 2002 Repovš–Semenov survey; the bodies of the citing papers; MathSciNet.
* The proofs of the cited standard theorems (Michael's selection theorem, Markushevich bases, Tietze) and of Gutev's Corollary 6.18.
* The sketches in STATUS.md on nonseparable deficiency one, which are not claimed as results.
