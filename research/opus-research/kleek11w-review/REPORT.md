# Referee report on `kleek11w/PROOF.md` (Klee K11, last part: wC and h(O,C) ≤ wC)

*AI-generated referee report; not a substitute for human peer review.* 25 December 2026.

## Verdicts

| Claim | Verdict |
|---|---|
| 1. h(O,C) ≤ wC is false for every n ≥ 3 (rounded simplex × [−1,1]; exponential gap for n ≥ 4) | **correct** |
| 2. n+1 ≤ wC ≤ 2n−1 for every smooth C; value 3 for n = 2 | **correct** |
| 3. wC ≤ 2n−2 for O-symmetric C with C² boundary, n ≥ 3; hence exactly 4 for such bodies in E³ | **correct**, but C² is not in Klee's question |
| Is Klee's statement, as he meant it, refuted? | **Yes as printed** in the only accessible edition. No other reading I tried is consistent with the page and rescues it. One reservation: that edition is a 2010 retyping, and Klee's argument for n = 3 is not recorded, so I cannot say where it fails. |

I tried to break every step and found no error. The remarks at the end are optional improvements.

## A. The source

**Obtained and read:** pp. 29–33 (K11 and Grünbaum's comments) of
[Unsolved Problems in Intuitive Geometry](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf).
The quotations in PROOF.md §1 agree with it word for word.
**Status of that text.** It is not a scan. Grünbaum's preface says a student typed it in 2010 from his own faded mimeographed copy, the only original
he could find, and that "obvious typos were corrected". The [university repository item](https://digital.lib.washington.edu/researchworks/items/65ebe32f-fa72-469b-97a0-c2009ac7911a)
also holds a 63-page typeset PDF from 2010, not the purple original. So a transcription slip cannot be excluded outright; the cross-checks below make one that
matters unlikely.

**Definitions, as printed.**
* h(p,C): least k with convex bodies D₁,…,D_k, ∩D_i = C, such that for *each* D_i and *each* line L through p, D_i ∩ L is longer than C ∩ L. It is not
  an illumination number or a number of homothets. Klee's identity h(O,C) = f{C°}, with f the least number of closed sets covering a body, none containing
  two antipodal points (points in parallel supporting hyperplanes), fixes the meaning independently. I rederived it: D_i ∩ L = C ∩ L for the line L in
  direction u exactly when D_i° meets both supporting hyperplanes of C° orthogonal to u. His example (parallelogram: 4 at the centre, 3 elsewhere) also fits.
* wC: least k such that the whole boundary B is covered by k sets H_x ∩ N_x, the *same* x in both factors, strict inequalities.
* "Smooth" is defined in K11 itself: a unique supporting hyperplane at each boundary point (equivalently C¹). Rotundity ("no line segment in the boundary") is a
  separate notion and is not assumed. C² is not assumed.

**Could Klee have meant something else?** I tested the variants.

| Variant | Effect |
|---|---|
| H_x ∩ N_{x'} with independent x, x', or closed half-spaces | the number can only go down, so the counterexample stands |
| N_{−x} for N_x (sign slip) | impossible: a point farthest from O has n_y parallel to y and is never covered |
| C smooth **and rotund** | the inequality is *true*, but trivially: C° is then smooth and h = f{C°} = n+1 ≤ wC in every dimension. Klee states fS_n = n+1 on the same page, so he would not call this provable only for n = 3; and McMinn's theorem (directions of *segments* in the boundary of a body in E³ form a null set) would be irrelevant. So he had boundaries with segments in mind |
| h(O,C°) = f{C} instead of h(O,C) | also trivially true in all dimensions (f = n+1 for smooth C); same objection |
| the x's in general position with respect to segment directions (the likely use of McMinn) | does not help: hitting is an open condition, so the four vectors for the prism may be perturbed off any null set. Checked numerically |
| reversed inequality wC ≤ h(O,C) | not refuted by this example, but it is not what is printed, and the text needs w as an *upper* bound for h to be relevant to Borsuk's problem |

A plausible source of the slip: covering y ∈ B by H_x ∩ N_x controls one point y of a face, but a body D ⊇ C that supports C at a relative interior point
of a facet contains the *whole* facet in its boundary, including points outside H_x. That is exactly what Lemma 1 uses. This is my guess, not a documented fact.

**Where the inequality does hold** (not in PROOF.md; it puts the refutation in proportion). With h(O,C) = f{C°}:
* true for rotund smooth C, and for every O-symmetric smooth C (C° is rotund and symmetric, so f{C°} = n+1 by Klee's own remark);
* true in E³ when O is an equireciprocal point (C° has constant width, f = 4 ≤ wC). So for n = 3 the case tied to Borsuk's problem survives;
* **false in large dimensions even when O is equireciprocal.** By Kahn–Kalai fW_n grows like c^√n, hence exceeds 2n−1 ≥ wC (Theorem 1). Take W of constant
  width with fW > 2n−1, O inside, C = W°, which is smooth because W is rotund. So Klee's hope fails in the class he cared about too.

## B. Claim 1, n = 3 (and the general prism)

*Lemma 1.* Checked. A supporting plane of D_l at a relative interior point of F_i supports Q as well, so it is the plane of F_i, and F_i ⊂ ∂D_l. If two opposite facets share l, the
line through z and −λz meets D_l and Q in the same segment. Only O ∈ int D_l is used, and it holds since Q ⊂ D_l.
*Lemma 2.* Checked. For z ∈ relint F_i, z − ρm_i lies in the relative interior of the face of Q_ρ with normal m_i for small ρ, so the same points z, −λz serve C_ρ. The body is smooth
(a ball of radius ρ inside touches every boundary point).
*Lemmas 3, 4.* Recomputed by hand, all cases of (t, s, m), including m = 0 and s = 0. Correct.

A simplification that removes the limit in Lemma 0: every pair of C_ρ is (q+ρu, u) with (q,u) a pair of Q_ρ, and if x hits (q,u) it hits (q+ρu, u). So
w(C_ρ) ≤ w(Q_ρ) for *every* ρ. For the prism, Q_ρ is again a prism over a regular simplex centred at O, so the example is explicit.

`check_prism.py` does not sample the polytope: for each face F with normal cone N(F) and each subset of X it solves two small linear programs, which together decide (in floating point,
with margins far above rounding error) whether some pair is missed. Triangle of circumradius 1, height 2, X = {(−p_i, −0.1)} ∪ {(0,0,1)}:
* n = 3, all 20 faces: margin 0.100, 0.098, 0.090 for ρ = 0, 0.02, 0.1; n = 4, all 44 faces: margin at least 0.09. Randomly perturbed X still works. Dropping one vector fails.
* All pairs among the 5 facets of C_ρ (6 for n = 4) are opposite in relative interiors, with positive slack also at ρ = 0.1.
* Direct samples on the smooth body with ρ = 0.1, 400,000 points of each type, smallest margin: rounded vertices 0.100, horizontal edges 0.100, vertical edges 0.360, sides 0.410, top and bottom 0.100.

So this body has wC = 4 and h(O,C) ≥ 5. Independent confirmation through Klee's identity: the five points of C° dual to the facets are pairwise antipodal, so f{C°} ≥ 5.

## C. Claim 1, n ≥ 4

Used: acute sets with 2^{n−1}+1 points exist in Eⁿ for every n. This is the stated theorem of
[Gerencsér–Harangi](https://arxiv.org/abs/1709.03411) (abstract: "for any dimension d"). Also used: an acute set in E^{n−1} has at most 2^{n−1} points
(Danzer–Grünbaum), needed only to see that the hull is n-dimensional. Both are applied correctly. The angle computation, the strictness, positivity of ⟨z,p_i⟩ and the passage to
facets of the polar polytope are right. 2^{n−1}+1 > 2n−1 holds from n = 4 on; for n = 3 there is equality, so part (a) is really needed there.
`check_acute4.py` finds 9 integer points in E⁴ and verifies exactly that they are acute and strictly antipodal, so h ≥ 9 > 7 ≥ w for n = 4 does not rest on the citation.

## D. Claims 2 and 3

*Lower bound n+1.* Lusternik–Schnirelmann for n open sets on S^{n−1}. Correct; it uses only the factor H_x.
*Upper bound 2n−1.* Case 1 holds for every δ > 0 with no compactness (s y_i ≥ 0, s m_i ≥ 0 and δy₁, δm₁ > 0). Compactness is applied only to {y₁ ≤ 0 or m₁ ≤ 0}, which is closed and does not contain
(y₀,e₁). The flagged danger does not arise. The three cases are exhaustive.
*Theorem 3.* The order is: η from n; then r (so N) from η and the Taylor expansion at y₀; then δ. N does not depend on δ, so the final compactness argument is legitimate. I rechecked (i)–(iv), the
constants (|p_i| > 2δR and |g_i| > δ when η < 1/(8√n)), and the reflection −X_δ at −y₀. n ≥ 3 is used exactly where stated. The proof needs only that ∇φ is differentiable at one farthest
point with a symmetric derivative, not C² everywhere.

`check_smooth.py`: bodies given by support functions, samples down to distance 10⁻⁶ from y₀.
* Theorem 1: 20 bodies in n = 2, 3 (off-centre ellipsoids, one with axis ratio 50, rounded polytopes, constant width with O centred and off-centre). The 2n−1 vectors work with δ = 1 or 0.1 in all of them. The control
  with −δ fails in all of them, so the sampling does see the critical point.
* Theorem 3: six symmetric bodies in E³; the four vectors work in the principal basis. A basis rotated by 0.6 rad fails for the thin ellipsoid at δ = 10⁻⁵, so the choice of eigenvectors matters.

These are floating-point sanity checks, not proofs. The author's `verify.py` also ran (27 s) with the expected output.

## E. What part of the PROBLEM is answered

Klee asks, *for each n*, for three maxima over **smooth** (C¹) bodies.
* n = 2: fully answered, 3 in all three classes (each contains the disc). It is an easy case.
* n ≥ 3, all smooth bodies: open, in [n+1, 2n−1]; for n = 3 it is 4 or 5.
* n ≥ 3, O-symmetric: C² is an **extra hypothesis**. Klee's maximum for symmetric bodies in E³ is therefore *not* determined: it is 4 or 5. Approximation by C² bodies does not help, since Lemma 0
  gives w(K_j) ≤ w(K) for bodies K_j near K, the wrong direction. PROOF.md says this under "Not claimed"; any short summary should keep the words "C²".
* n ≥ 3, equireciprocal: open, in [n+1, 2n−1].

So the PROBLEM is answered only for n = 2. The main result is the refutation of the accompanying inequality.

## Literature

* **Grünbaum's comments (2010)** on K11: read; no mention of w or of the inequality.
* **Grünbaum, [Strictly antipodal sets](https://faculty.washington.edu/moishe/branko/BG35%20Strictly%20Antipodal%20sets.pdf)**, Israel J. Math. 1 (1963) 5–10: read in part. It cites Klee's notes and does not mention w or h. It proves
  that the largest strictly antipodal set in E³ has 5 points, and quotes acute sets of 2n−1 points in Eⁿ from Danzer–Grünbaum 1962. By polarity, smooth bodies in E³ with h(O,C) ≥ 5 were thus
  within reach by 1963. What is new here is the comparison with w. PROOF.md should cite this.
* **Chambers, Zenodo [25583937](https://zenodo.org/records/25583937)**: RESULTS.csv (118 rows) checked. The only problem from Klee's notes is K22. Nothing on K11 or illumination.
* Searches: arXiv (3 queries), OpenAlex (3), Crossref (4), zbMATH Open (4; three returned nothing), and web searches, one restricted to hexagonmath.org and zenodo.org. No treatment of w or of the inequality was found.
* **Not reached:** Grünbaum's survey "Borsuk's problem and related questions" (Proc. Sympos. Pure Math. 7, 1963, 271–284), which is not on his publications page, and Boltyanski–Martini–Soltan, *Excursions into Combinatorial Geometry*. The
  survey is the likeliest place for an old remark on K11, so novelty stays provisional until someone reads it.

## Optional improvements to PROOF.md

1. State that the source is a 2010 retyping (the link text "scan/retyped edition" is ambiguous).
2. Add the scope of the inequality from section A, in particular that it fails for equireciprocal O in high dimensions and holds for symmetric C.
3. Cite Grünbaum 1963 for five strictly antipodal points in E³.
4. Replace the limit argument for w(C_ρ) by the direct inequality in section B.
5. Weaken C² in Theorem 3 to second-order differentiability at one farthest point.

## Scripts

Run with `/tmp/claude-0/s/312268495144/scratchpad/swarm/venv/bin/python` in this folder: `check_prism.py` (1 min, ends with "prism OK"), `check_smooth.py` (10 s), `check_acute4.py` (under 1 s).

## Not checked

The proof in Gerencsér–Harangi (statement only, plus my own n = 4 example); McMinn's paper; Klee's original typescript; the author's exploratory searches suggesting wC = n+1; bodies in n ≥ 4 for
Theorem 3 numerically; whether wC = 5 can occur in E³.
