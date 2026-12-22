# Referee report: the convex-dimension half of Question 1 (planar ellipses)

*AI-generated referee report. It has not been peer reviewed.*

Note reviewed: [`adaricheva-kincses-ellipsoid-convex-dimension-threshold.md`](../../major-open-problems-2026-12-16/geometry/adaricheva-kincses-ellipsoid-convex-dimension-threshold.md) (called "the note").

## Verdict

| Statement | Verdict | Rests on |
|---|---|---|
| (a) Every convex geometry of convex dimension at most 3 is represented by ellipses in the plane | **Correct.** The note proves it in full; I rederived it. | Only the standard description of a convex geometry by orders |
| (b) Some convex geometry of convex dimension 4 is not | **Correct, given Goel's theorem.** The note proves the reduction; I rederived it. | Goel, Theorem 1.1(1): an unrefereed preprint, but this theorem has a machine-checked Lean proof |
| The smallest convex dimension is 4 | **Correct, given Goel's theorem.** | (a) and (b) |

No mathematical fix is needed. Two references need small corrections (Section 7).

**Question 1 is settled in full** by the note together with [`ellipse6`](../ellipse6/PROOF.md): smallest cardinality **7**, smallest convex dimension **4**. The inputs that no journal has refereed are listed in Section 6.

## 1. The question and the definitions

K. Adaricheva et al., *Convex geometries representable with colors, by ellipses on the plane, and impossible by circles*, [arXiv 2206.05636](https://arxiv.org/abs/2206.05636), Section 1:

> "Question 1. What is the smallest cardinality of the base set and the smallest convex dimension of a geometry that cannot be represented by ellipses on the plane?"

- **Convex geometry** (Definitions 3 and 4 there): a closure system (X, φ) with φ(∅) = ∅ and the anti-exchange property. Equivalently, the closed sets contain ∅ and X, are closed under intersection, and every closed Y ≠ X has a closed one-point extension.
- **Convex dimension.** That paper only says informally that cdim measures "the size of maximal anti-chain of closed sets", citing Edelman and Saks. The precise definition ([arXiv 2308.07384](https://arxiv.org/abs/2308.07384), Definition 2.9; also [Kincses](https://arxiv.org/abs/1701.03333)) is the smallest number of total orders that generate the geometry. Edelman and Saks: this is the largest antichain of *meet-irreducible* closed sets.
- **Representation.** Definition 7 is stated for circles: φ(Y) = {x : x̃ ⊆ conv(∪_{y∈Y} ỹ)}, where x̃ is the set of points of x. For ellipses the same operator is used. The space is **the plane**. Circles of radius 0 are allowed, so a careful answer should also exclude degenerate ellipses. The note and `ellipse6` both do.

I read the question as asking for two separate minima. That is the reading used by `ellipse6` and by the note.

## 2. What must be proved, and who proves it

"The smallest convex dimension is 4" needs both (a) and (b).

- **(a) is proved in the note** (its Sections 1 and 2, case q = 3), without Goel. Kincses's published theorem gives only ellipsoids in R^q for convex dimension q, so it does not give this.
- **(b) is quoted in part.** The note takes from Goel a finite poset of order dimension 4 that is not the inclusion order of planar ellipses. It proves the step from this poset to a convex geometry, and the removal of degenerate ellipses.
- "Exactly 4" in (b) uses (a), or simply that the poset has order dimension 4.

## 3. Check of (a)

Rederived step by step for q = 3.

- *Slots.* Barycentric coordinates ℓ_i of an inscribed regular triangle sum to 1, so Σ ℓ_i² ≥ 1/3. Each ℓ_i² is a trigonometric polynomial of degree at most 2 on the circle, equal to 1 at u_i and 0 at the other two test directions.
- *x in the closure of S, x not in S.* In each order some s_i in S has rank at least r_i(x) + 1. At any u the largest of the three summands of F_x is at least F_x/3, so max_S F ≥ (B/3) F_x. Since F_x ≥ 1/3 and B > 3, the margin is positive and uniform.
- *x outside the closure.* Some order j has r_j(x) > r_j(s) for all s in S, and at u_j only slot j is nonzero. So F_x(u_j) > max_S F(u_j).
- *Ellipses.* h = ε b·u + sqrt(1 + 2ε uᵀAu) = 1 + εF + O(ε²), uniformly over the finite family. The strict margins survive for small ε.
- *Edge cases.* Convex dimension 1 or 2: repeat an order. S empty: both sides are empty. The ellipses are distinct and nondegenerate, so (a) holds under either convention on degenerate ellipses.

**Test on data.** All 199572 six-point geometries were sorted by convex dimension with my own code. For each of the 10725 classes with convex dimension at most 3, I built the ellipses of the note's formula and recomputed the geometry from their support functions, in floating point. It was the right geometry **every time**. This is a sanity check, not part of a proof.

| convex dimension | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| six-point classes | 1 | 396 | 10328 | 46332 | 66052 | 48772 | 20867 | 5611 | 1061 | 143 | 7 | 2 |

`ellipse6` says all of these are representable, which is consistent with (a) and does not conflict with (b).

## 4. Check of (b)

**The step from posets to geometries is correct.** Let P be a finite poset realized by four orders, and let G be the geometry these orders generate. Then y ∈ φ({x}) exactly when y ≤ x in all four orders, that is, when y ≤ x in P. If ellipses K_x represent G, then K_y ⊆ K_x exactly when y ∈ φ({x}), because K_x is convex. So P would be an inclusion order of ellipses. This is the argument of Adaricheva, Agarwal and Nevo for spheres.

**An explicit geometry.** With P = [M]⁴, order i can be taken as "compare coordinate i first, then the others". This is a realizer of the product order. `bridge.py` confirms the realizer, the singleton closures, the axioms and convex dimension 4 for [2]⁴ and for S₃ ⊕ [2]⁴.

**Degenerate ellipses.** Goel's theorem is about nondegenerate ellipses. The note puts the standard example S₃ below P. If an ellipse of an element of P were a segment or a point, the six ellipses of S₃ would lie in one line. Inclusion of intervals has order dimension at most 2, but S₃ has dimension 3. So all ellipses of P are nondegenerate, and Goel applies. The poset still has four realizing orders. Correct.

**The seven-point geometry of `ellipse6` does not help here.** `ellipse6` certifies one seven-point geometry that is not representable, not a list. Its convex dimension is **20**: the 20 three-element sets form an antichain of meet-irreducible closed sets, and my code confirms the value. So the two halves of the question are answered by different geometries. Whether some seven-point geometry of small convex dimension, for example 4, fails is unknown.

**Without Goel.** Goel's introduction quotes Alon and Scheinerman (1988) for the fact that not all posets of dimension 6 are planar ellipse orders. By the same step this gives a non-representable geometry of convex dimension at most 6. So (a) and the older literature alone leave 4, 5 or 6. I did not check the 1988 paper.

## 5. Goel's preprint

D. Goel, *The Felsner–Fishburn–Trotter (1999) Conjecture Is True: Not All 4-Dimensional Posets Are Planar Ellipse Orders*, [hexagon 2612.00626v1](https://hexagonmath.org/2612.00626v1), 7 December 2026, 36 pages; [Zenodo 24910679](https://doi.org/10.5281/zenodo.24910679) (version 3 of 22 December 2026 is there).

- **The statement is there and matches.** Theorem 1.1(1): for some M₀ there is no map E from [M₀]⁴ to the nondegenerate closed filled ellipses of R² with x ≤ y exactly when E(x) ⊆ E(y). M₀ is not explicit; the paper proves M₀ ≥ 6. Version 3 states the same theorem.
- **Status.** The Hexagon page says "A mix of human-written and AI-generated text" and "Human understanding: some parts". The author's statement says the work "was done overwhelmingly by AI models". The page shows no referee or journal.
- **Machine check.** The author published a Lean 4 proof of Theorem 1.1. It is registered as [PALOMAR-2026-12-10-000024](https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000024&version=1), and [MathWorld](https://mathworld.wolfram.com/EllipseOrder.html) cites it.

What I checked about the Lean proof:

- I read the statement `thm_1_1_main` and every definition it uses in `RegistryChallenge.lean`. It says exactly what the note needs: ellipses are sets given by a positive definite quadratic inequality, the order on `Fin 4 → Fin M` is coordinatewise, and the embedding condition is "x ≤ y if and only if E x ⊆ E y". There are no extra hypotheses.
- The registry's report says that two proof checkers (con-ron and nanoda) accepted it, with only the three standard axioms of Lean allowed.
- The source at the registered commit has the same SHA-256 values for the statement file and the solution file as the registry record. The later tag v2.02 has an identical `lean` folder.
- A text search of the 76000 lines found no `sorry`, `axiom`, `native_decide` or similar escape, except the nine intended `sorry` in the statement-only file.

I did **not** rebuild the Lean proof: it needs more memory than this session's rules allow. I read quickly through Sections 1 and 2 of the written proof (preliminaries, Ramsey lemmas, the split into two cases) and noticed no error, but this was not a line-by-line check. I did not check Sections 3 to 6, which carry the main argument. My confidence in (b) comes from the machine check, not from the written proof.

## 6. What "settled in full" rests on

| Part | Unrefereed input | Check so far |
|---|---|---|
| Size at least 7 | `ellipse6`: exact computer certificate for 199572 cases | [independent AI referee](../ellipse6-review/REPORT.md), exact recheck |
| Size at most 7 | short proof in `ellipse6` (from an earlier note here) | same referee |
| Convex dimension at least 4 | the note, Sections 1 and 2 | this report |
| Convex dimension at most 4 | the note, Section 3, and Goel's Theorem 1.1(1) | this report for the note; Lean check for Goel |

No human expert has reviewed any of the four, as far as I know.

## 7. Suggested wording and corrections

**For the branch index:**

> Question 1 of Adaricheva et al. is answered in full: the smallest size is 7 and the smallest convex dimension is 4. The size is proved in `ellipse6`. The convex dimension is proved in the earlier note `adaricheva-kincses-ellipsoid-convex-dimension-threshold.md`: its lower bound (dimension at most 3 is always representable) is self-contained, and its upper bound uses a December 2026 preprint of D. Goel, which is AI-assisted and not refereed but has a machine-checked Lean proof. An independent AI referee confirmed both parts of the note; the Lean proof was not rebuilt here. Different geometries attain the two minima: the seven-point example has convex dimension 20, and no explicit example of dimension 4 is known. No human expert has reviewed this.

Do not claim Goel's theorem, or the conjecture of Felsner, Fishburn and Trotter, as a result of this repository.

**In `ellipse6/PROOF.md` and its review:** the sentences saying that the convex-dimension half is not addressed or stays open should point to the note and to this report.

**In the note:**
1. The link to Goel's Theorem 1.1 opens PDF page 4. The theorem and Proposition 1.2 are on page 3.
2. It says the cardinality question "is not answered here". Add a pointer to `ellipse6`.
3. Optional: mention the Lean proof, and the explicit geometry of Section 4 above.

## 8. Priority

Searched on 22 December 2026: the web, arXiv, Hexagon, Zenodo, OpenAlex (including the papers citing the three source papers), zbMATH and the Palomar registry.

- I found no other work that answers the convex-dimension half, and none that states (a) for convex hulls.
- The *poset* version of (a), that every poset of dimension 3 is an ellipse order, is older. It is on [Trotter's problem list](https://trotter.math.gatech.edu/rprob.html), which also has the conjecture Goel proves. Goel gives a short proof as Proposition 1.2.
- Goel cites the paper on spheres and Kincses, but a text search of versions 1 and 3 finds no mention of convex dimension or of Question 1. So the link between the two appears to be new in the note.

## 9. Not checked

- Sections 3 to 6 of Goel's written proof, and a rebuild of the Lean proof.
- The registry's checking process itself.
- The higher-dimensional case of the note, beyond seeing that the same proof works for every q. The plane needs only q = 3.
- The note's reference to Czédli, Corollary 4.6, and the 1988 paper of Alon and Scheinerman.
- The journal version of the source paper. Question 1 was read in the arXiv version.
- Google Scholar and MathSciNet were not searched.

## 10. Rerun

Python with numpy. `geoms6.txt` is the output of `../ellipse6-review/enumerate.cpp`.

```
python3 bridge.py
    [2]^4 : points 16 realizer True ... convex dimension 4
    S_3 below [2]^4 : points 22 realizer True ... convex dimension 4
python3 cdim.py geoms6.txt 20000        # about 6 minutes
    seven-point geometry: closed sets 106 meet-irreducibles 26 convex dimension 20
    six points, number of classes by convex dimension: {1: 1, 2: 396, 3: 10328, ...} total 199572
    convex dimension <=3, sample 10725 : orders wrong 0 ; ellipses of the note give another geometry 0
```
