# The smallest convex geometry not representable by planar ellipses has seven elements

*AI-generated research draft. It has not been peer reviewed. The six-element part is computer-assisted, with exact integer arithmetic.*

## The question and the verdict

K. Adaricheva et al., *Convex geometries representable with colors, by ellipses on the plane, and impossible by circles* ([journal](https://link.springer.com/article/10.1007/s44146-024-00112-2), [arXiv 2206.05636](https://arxiv.org/abs/2206.05636)), Question 1: "What is the smallest cardinality of the base set and the smallest convex dimension of a geometry that cannot be represented by ellipses on the plane?"

**Verdict: the cardinality half is SOLVED. The answer is 7.** The convex-dimension half is not addressed here. An independent AI referee rederived the written proof, rechecked all 199572 certificate lines exactly with separate tools and a different method, and found no error ([report](../ellipse6-review/REPORT.md)). No human expert has reviewed it.

**Theorem.**
1. Every convex geometry on at most six points is represented by nondegenerate ellipses in the plane. The ellipses can be taken as close to one fixed circle as desired.
2. The following convex geometry on seven points is not represented by planar ellipses, even if segments and points are allowed as degenerate ellipses. The points are 1,...,6,z. A set is closed if it contains z, or if it does not contain z and has at most three elements.

Part 2 and the published five-element result had already reduced the answer to six or seven. Part 1 is the new step. Section 5 repeats the proof of part 2 so that this file is self-contained.

## 1. Definitions

A *convex geometry* on a finite set X is a family F of subsets ("closed sets") that contains ∅ and X, is closed under intersection, and has the extension property: for every C in F with C ≠ X there is x ∉ C with C ∪ {x} in F. Write φ(A) for the smallest closed set containing A.

Compact convex sets K_x (x in X) *represent* F if, for every nonempty A ⊆ X, φ(A) = {x : K_x ⊆ conv(∪_{a∈A} K_a)}. By convention φ(∅) = ∅.

Let h_x(θ) = max{p·u : p ∈ K_x}, with u = (cos θ, sin θ), be the support function. The support function of conv(∪_{a∈A} K_a) is max_{a∈A} h_a, so representation means

  φ(A) = {x : h_x ≤ max_{a∈A} h_a on the whole circle}  for all A ≠ ∅.  (1)

## 2. A sufficient condition

**Lemma 1.** Let F be a convex geometry on X with closure φ, and let f_x (x in X) be real functions on the circle such that

- (a) for every x and every inclusion-minimal A with x ∈ φ(A) \ A, max_{a∈A} f_a(θ) > f_x(θ) for every θ;
- (b) for every closed C ≠ ∅, X that has exactly one closed one-point extension, there is a θ with f_i(θ) < f_j(θ) for all i ∈ C, j ∉ C.

Then (1) holds with f in place of h.

*Proof.* Let ψ(A) be the right side of (1) for f, and ψ(∅) = ∅. ψ is monotone. "Minimal" in (a) means minimal among the sets A with x ∉ A and x ∈ φ(A). Such an A is nonempty because φ(∅) = ∅.

φ(A) ⊆ ψ(A): let x ∈ φ(A). If x ∈ A, this is trivial. Otherwise A contains a minimal A' as in (a), and f_x < max_{A'} f ≤ max_A f everywhere.

ψ(A) ⊆ φ(A): call C *good* if ψ(C) = C. ∅ and X are good. A set C as in (b) is good, because at the given θ every j ∉ C has f_j(θ) > max_C f(θ). An intersection of good sets is good, because ψ is monotone and A ⊆ ψ(A). Every closed set is good, by downward induction on size: if a closed C ≠ X has two different closed extensions C ∪ {x} and C ∪ {y}, then C is their intersection, and otherwise it has exactly one extension, so it is ∅ or is covered by (b). Therefore ψ(A) ⊆ ψ(φ(A)) = φ(A). ∎

## 3. From trigonometric polynomials to ellipses

**Lemma 2.** Suppose the functions f_x = c0 + c1 cos θ + c2 sin θ + c3 cos 2θ + c4 sin 2θ, with real coefficients depending on x, satisfy (a) and (b) for F. Then F is represented by nondegenerate ellipses arbitrarily close to the unit circle.

*Proof.* For small ε > 0 let K_x be the ellipse with centre ε(c1, c2) and matrix

  Q = (1 + 2εc0) I + 2ε [[c3, c4], [c4, −c3]],

that is, K_x = ε(c1,c2) + Q^{1/2}(unit disk). Q is positive definite for small ε. The support function is

  h_x(θ) = ε(c1 cos θ + c2 sin θ) + sqrt(1 + 2ε(c0 + c3 cos 2θ + c4 sin 2θ)),

because uᵀQu = 1 + 2ε(c0 + c3 cos 2θ + c4 sin 2θ). Hence g_x := (h_x − 1)/ε converges to f_x uniformly on the circle as ε → 0.

Condition (a) consists of finitely many strict inequalities between continuous functions on a compact set, so each holds with a positive margin. Condition (b) consists of finitely many strict inequalities at chosen points. Both therefore hold for the g_x once ε is small enough. By Lemma 1, (1) holds for the g_x. The map t ↦ 1 + εt is increasing, so (1) also holds for the h_x. ∎

## 4. All geometries on at most six points

**Fewer than six points.** Let F be a convex geometry on X with |X| < 6. Add a set E of 6 − |X| new points and let F' = {C ∪ S : C ∈ F, S ⊆ E}. This is a convex geometry on six points, and φ'(A) = φ(A) for A ⊆ X. A representation of F' restricted to X represents F. So six points suffice.

**The list is complete.** The program starts from the family of all subsets of {0,...,5}. It repeatedly deletes one closed set and keeps the results that are convex geometries, up to relabelling. This reaches every convex geometry, by the following standard fact.

**Lemma 3.** If F is a convex geometry on X and F ≠ 2^X, there is a set A ∉ F such that F ∪ {A} is a convex geometry.

*Proof.* Let K be an inclusion-minimal member of {φ(B) : B ∉ F}. So K is closed, and some B ∉ F has φ(B) = K, hence B ⊊ K. Suppose K \ {y} were closed for every y ∈ K. Pick y ∈ K \ B; then φ(B) ⊆ K \ {y}, a contradiction. So there is y ∈ K with A := K \ {y} ∉ F. Then φ(A) = K, since A ⊊ φ(A) ⊆ K.

Extension property for F ∪ {A}: A ∪ {y} = K ∈ F, and the other members of F keep their extensions.

Intersections: let C ∈ F. If K ⊆ C then A ∩ C = A. Otherwise D = K ∩ C is a closed proper subset of K. Every subset of D has its closure inside D, so that closure is a proper subset of K, and by minimality of K the subset is itself in F. In particular A ∩ C ⊆ D is in F. ∎

Undoing these additions one at a time leads from 2^X down to F through convex geometries. Relabelling commutes with deletion, so it is enough to keep one representative per class. The enumeration gives 199572 classes, which agrees with [OEIS A224913](https://oeis.org/A224913) (1, 2, 6, 34, 672, 199572 for n = 1,...,6).

**The certificate.** `certificate.txt.xz` has one line of 25 integers for each of the 199572 classes, in increasing order of the canonical bit mask. The integers are the coefficients (c0,c1,c2,c3,c4) of f_1,...,f_5, and f_0 = 0. `verify.cpp` recomputes the list of geometries and checks (a) and (b) for each line, in integer arithmetic only.

- *Parametrisation.* The two half circles cos θ ≥ 0 and cos θ ≤ 0 are cos θ = s(1−t²)/(1+t²), sin θ = 2st/(1+t²) with s = ±1 and t ∈ [−1,1]. On each, (1+t²)² f is a polynomial of degree at most 4 in t, with integer coefficients. The factor (1+t²)² is positive and common to all six functions.
- *Check of (b).* The program looks for a witness among the 258 rational directions t = a/64, and compares exact integers there. If none works, the line is rejected.
- *Check of (a).* For each pair (A, x) the program must show that on [−1,1] at least one of the quartics f_a − f_x (a ∈ A) is positive at each point. An interval is accepted if one of these quartics has all five Bernstein coefficients on it positive, which forces it to be positive on the closed interval. Otherwise the interval is halved (de Casteljau, scaled by 16 to stay in the integers) and both halves must be accepted. If the depth exceeds 14 the line is rejected.
- *Size of the integers.* The program rejects coefficients above 32767 in absolute value. The initial Bernstein values are then below 2^40, and 14 halvings multiply the bound by at most 2^56, so they fit in the 128-bit integers used.

Rejection can only be too cautious. Acceptance proves (a) and (b).

Result of the run:

```
convex geometries on 6 points up to isomorphism: 199572
largest coefficient 2342
verified 199572, failed 0
ALL VERIFIED
```

So each of the 199572 classes has functions satisfying (a) and (b), and part 1 follows from Lemma 2. ∎

## 5. The seven-element geometry

*It is a convex geometry.* The intersection of two sets containing z contains z. An intersection in which one set avoids z avoids z and has at most three elements. A closed set without z can be extended by z, and a closed set containing z by any missing point.

*It is not representable.* Suppose K_z, K_1,...,K_6 are ellipses (possibly segments or points) that represent it, with support functions h_z, h_i. Let U_i = {u : h_z(u) > h_i(u)}, an open subset of the circle, and A(u) = {i : u ∈ U_i}.

**Claim: U_i has at most four boundary points.**

- *K_z nondegenerate.* An invertible affine map x ↦ Tx + b changes h_K(u) into h_K(Tᵀu) + b·u, where h_K is extended to be positively homogeneous. It thus carries U_i to its image under a homeomorphism of the circle, so we may assume that K_z is the unit disk. Write h_i(u) = a·u + sqrt(uᵀQu) with Q positive semidefinite. At a boundary point h_i(u) = 1, so (1 − a·u)² − uᵀQu = 0. The left side is a trigonometric polynomial of degree at most 2, so it has at most four zeros or vanishes identically. If it vanishes identically, its odd part −2a·u is zero, so a = 0 and uᵀQu = 1 on the circle. Then K_i = K_z and U_i is empty.
- *K_z a segment or a point.* h_z(u) > h_i(u) means that u·v > h_i(u) for one of the at most two endpoints v of K_z. By compactness of K_i, {u : u·v > h_i(u)} = {u : u·(v − x) > 0 for all x ∈ K_i}. This is the trace on the circle of an open convex cone that contains no two opposite vectors, so it is empty or one open arc. A union of two arcs has at most four boundary points.

**Counting.** For every u, |A(u)| ≤ 3: if four indices had h_i(u) < h_z(u), then K_z would not lie in the hull of those four sets, but z is in the closure of every 4-subset of {1,...,6}. For every 3-subset R of {1,...,6}, z ∉ φ(R), so some u has h_z(u) > h_i(u) for all i ∈ R. Then R ⊆ A(u), and so A(u) = R. The three strict inequalities persist near u, and there again A = R by the upper bound. So we can choose u_R with A(u_R) = R that is not a boundary point of any U_i.

The 20 directions u_R are distinct and cut the circle into 20 disjoint open arcs. At the two ends of an arc the sets A are different 3-sets, so at least two indices i are in exactly one of them, and each such U_i has a boundary point inside the arc. Hence there are at least 40 pairs (i, boundary point of U_i). The claim allows at most 6 · 4 = 24. This is a contradiction. ∎

## 6. How the certificate was found (not part of the proof)

A random search over sextuples of degree-2 trigonometric polynomials reached all but 92 classes. The other 92 were found by alternating linear programming. For fixed witness directions in (b) and a fixed choice of the maximal function in (a) at each sampled direction, the conditions are linear in the 30 coefficients. The starting points were known solutions for geometries with a similar family of closed sets. Margins were then enlarged by hill climbing. The coefficients were then rounded to small integers and accepted only after the exact check. The search was in floating point, and nothing in the proof depends on it.

## 7. Files, commands and checks

| File | Role |
|---|---|
| `certificate.txt.xz` | 199572 lines of 25 integers (3.9 MB) |
| `verify.cpp` | exact verifier used in the proof |
| `crosscheck.py` | independent floating-point cross-check (needs numpy) |

```
g++ -O2 -o verify verify.cpp
xz -dc certificate.txt.xz | ./verify            # about 1 minute of CPU; expected output in Section 4
xz -dc certificate.txt.xz | python3 crosscheck.py
```

Expected output of the last command: `lines 199572  not a convex geometry 0  different convex geometries 199572`.

Other checks made:

- In a copy of the certificate with two lines swapped and one line negated, `verify` rejected exactly those three lines.
- For 404 classes (400 random, 4 that were hard to find) the actual ellipses of Lemma 2 were built with a small ε, and the hull closure was computed on 40000 directions in floating point. It agreed with the target geometry every time.
- The axioms for the seven-element geometry of Section 5 were checked by direct enumeration.

`crosscheck.py` is a second, independent check in floating point, and is not part of the proof. It does not enumerate geometries. From each certificate line it computes the closed sets directly, as intersections of the lower sets {j : f_j ≤ f_i} that occur between consecutive crossings of the six functions, and it counts the different geometries obtained. Finding 199572 different classes, together with the published count, confirms the result without relying on the enumeration in `verify.cpp`.

## 8. What is not claimed

- Nothing is claimed about the smallest convex dimension, the other half of Question 1.
- No explicit ε is given for the ellipses. Lemma 2 only shows that every sufficiently small ε works.
- Nothing is claimed about which seven-element geometries other than the one above fail.
- The six-element statement relies on the correctness of `verify.cpp`, of the compiler and of the machine. No human has read the 199572 cases.

## Remarks added after the review

- The seven-point example and its obstruction come from an earlier note in this repository,
  `research/major-open-problems-2026-12-16/geometry/adaricheva-ellipse-obstruction-seven-elements.md`. The new part here is the
  six-point statement.
- Related work that does not settle the question: Kincses, arXiv:1701.03333; Song, arXiv:2512.14972.
- The source's definition of a representation includes that the empty set is closed.
- The referee found that the integers in `verify.cpp` stay below 2^80, so the 128-bit bound holds with more room than stated.

## Remark added later: the convex-dimension half of Question 1

This document and its review treat the second half of Question 1 (the smallest convex dimension of a convex geometry not
representable by ellipses) as open. That was an oversight of this branch: an earlier note in this repository,
[`adaricheva-kincses-ellipsoid-convex-dimension-threshold.md`](../../major-open-problems-2026-12-16/geometry/adaricheva-kincses-ellipsoid-convex-dimension-threshold.md),
answers it: the smallest convex dimension is 4. An independent AI referee has now checked that note
([report](../ellipsedim-review/REPORT.md)):

- every convex geometry of convex dimension at most 3 is representable by plane ellipses: proved in the note itself,
  rederived by the referee (the corresponding statement for posets is older and is not claimed);
- some geometry of convex dimension 4 is not representable: this uses Theorem 1.1(1) of D. Goel's preprint
  (hexagonmath.org/2612.00626, December 2026; AI-assisted, not refereed, with a public machine-checked Lean proof that
  was read but not rebuilt here). Goel's theorem is not ours.

So Question 1 is answered in full by the two documents together: smallest size 7, smallest convex dimension 4, subject
to those inputs and to review by a human expert. The two minima are attained by different geometries: the seven-point
geometry certified here has convex dimension 20 (computed by the referee), and no explicit non-representable geometry of
convex dimension 4 is known.
