# Referee report on `research/opus-research/lassak/PROOF.md`

AI-generated review, 22 December 2026. Not peer reviewed; a specialist in convex geometry should still read the proof.

**Verdict: correct.** I rederived every step and found no gap. Requested changes: one missing citation (Dekster 1993) and some
small additions to the exposition (listed below). The literature search found no earlier solution, but one relevant paper could not be read.

## 1. Statement and definitions: exact

- Checked against the PDFs of the 2015 paper (pp. 562–563) and of arXiv:2012.13652v3 (pp. 33 and 43). The quoted Problem 10 is verbatim and
  Problem 9 is the same question. The width determined by K is the minimum thickness of K ∩ K* over supporting K* ≠ K, as used.
- "Centers in bd C" and "centers in C" agree, since a center lies in the boundary of a hemisphere containing C.
- Polar translation: H(p) supports C iff p ∈ ∂D; centers n, m as in (1); n·m = −cos s, so thickness π − s. No degenerate case is lost: a
  convex body is closed without antipodes, so it lies in an open hemisphere, p and q are never antipodal, and s ≥ 2 arcsin(sin r).
- Nonsmooth bodies: width at H(p) is π − F(p) for every p ∈ ∂D, with no smoothness needed. The proof ends with F constant, which is
  Lassak's definition itself; no "constant diameter = constant width" theorem is used.

## 2. Steps rederived

| Step | Result |
|---|---|
| §1 (1a)–(1d) | Correct. |
| §2, diam D > π/2 | Correct. The case a₂ = 0 is covered; the open-closed argument is sound. It is also §3 of the earlier note. |
| Lemma 1 | (i), (ii), (iii) correct. The interchange of pairs in (ii) is harmless; 0 ≤ s'−s < π/2 holds because all lengths are ≤ π/2. |
| Lemma 2 | Correct. u·Λu ≤ a\|Λu\|² and Λ ≤ aI with a < 1 exclude positive eigenvalues. Only x must be a normal point, and only smooth x' near x are used. |
| Corollary 3, (4), (5) | Correct. "Almost every" is with respect to surface measure, equivalently Lebesgue measure in Y (bi-Lipschitz charts). (5) is an inequality of matrix measures: absolutely continuous part from Alexandrov, singular part ≥ 0. |
| §4 Step 3 | Correct. What is averaged is the support function f of the section Q (rotations of e^⊥), i.e. a rotation mean of Q. The *hypothesis* on pairs is **not** preserved and is not claimed to be; only (5) is, up to ω(δ), because ℓ is affine in ∇f and Π_Y does not depend on ∇f. |
| §4 Step 4 | Correct. −n₁·M(φ₀) = 1 − ch > 0 and n₁·X = (h+c)p·X > 0 give the uniform lower bound for ℓ near all contact points, hence smoothness of h_δ. |
| §4 Step 5 | Correct: h''+h = μ Y'·v'/(p·X), estimate (7), the uniform C^{1,1} bound, δ → 0 first and e → p last at a fixed φ₀. The factor is exactly 1 + h'²/h². |
| §5 | Correct. h' = 0 at both ends needs differentiability of h at the ends, which Lemma 4 supplies (C^{1,1} in a *neighborhood* of J). |
| §6 | Correct. A is continuous, (8) is quadratic, and ∇G is BV on almost every line; quadratic variation along fine partitions tends to 0. For d = 2, G' is monotone. |
| §7 | Correct. z is orthogonal to both ends of the limit pair, n(φ)+cp ∈ C with c = O(ζ_p), and the continuation to φ* = π/4 contradicts h(π/4) → ∞. |
| §8 | Correct. |

**Where positive curvature enters.** Only in a < 1 in Lemma 2. For a Euclidean rectangle with sides A, B and p a corner, h(φ) = A cos φ + B sin φ
on the normal arc. It is log-concave inside the arc, but h'(0+) = B ≠ 0: h is not differentiable at the ends, because the contact set there is a
whole flat side. So the proof breaks at the C^{1,1} claim of Lemma 4, for lack of the curvature bound of Lemma 2, as it should.

## 3. Numerical tests (floating point, evidence only)

`nice python test_lemma4.py` in this folder (under a minute; needs numpy only); independent of the author's script.

- **Lemma 4 on bodies that are not of constant width.** D = intersection of balls of radius r whose centers are pairwise at distance ≤ r. Then
  Corollary 3 holds almost everywhere, so Lemma 4 must hold, and D has vertices with full-dimensional normal cones. On arcs of normals at vertices with
  F(p) < π/2, (log h)'' was negative in all samples (1194 in S², 1056 in S³, r from 0.5 to 1.4; largest value −1.5·10⁻²; few samples at r = 1.4).
- **Control.** With centers too far apart, so that Corollary 3 fails, positive values occur (up to 7.3 in S², 1.7 in S³). The test can detect failure.
- **Inequality (3)** with the least admissible c, at random boundary points and planes: 180 samples in S² and S³, no violation.
- **Theorem, non-constant width example.** Spherical Reuleaux tetrahedron (edge 0.6 and 1.2): edge midpoints have a partner, at a distance
  larger than the edge, while the edge points tested at parameters 0.10 and 0.25 have none. The hypothesis fails, as the theorem requires.
- The author's `check_formulas.py` reruns with the stated output.
- **Bodies of revolution** cannot give a counterexample once S² is settled: for p ∈ ∂D and a partner q, rotating q by the stabilizer of the axis and
  p moves it into a given 3-dimensional subspace containing both, so the S² section through the axis inherits the hypothesis.
- Not tested numerically: Section 7 (a body near its hypothetical configuration was not built) and polars with thickness exactly π/2. These were checked by hand only.

## 4. Comparison with the earlier note

`lassak-orthogonally-supporting-lunes-converse.md` proves d = 2 (two pairs with four distinct ends must cross, by angle excess), thickness < π/2, strictly convex C, and
polytopes. I rechecked the crossing argument for d = 2, which is independent of the new proof. The conclusions agree in all these cases. For polytopes
Lemma 2 gives cot s = 0 on facets, hence s = π/2 at almost every point, matching the note's C = C°.

## 5. Priority

- **Missing citation, should be added:** B. V. Dekster, *Double normals characterize bodies of constant width in Riemannian manifolds*, Lecture Notes in Pure and
  Appl. Math. 144 (1993), 187–201, item [19] of Lassak's survey. The segment nm of an orthogonally supporting lune is a double normal of C, so this is the
  closest prior result by title, and PROOF.md §11 does not mention it. I could not obtain its text or an abstract. From the title and Dekster's definition of constant width (every boundary point and *every* normal there), I
  expect its hypothesis to be that every normal of C is a double normal. That is stronger than Lassak's hypothesis, which asks for only one suitable contact point per supporting hemisphere;
  the two coincide when C is strictly convex. Lassak's survey cites this paper and still lists Problem 10 as open. Someone with library access should
  read it, and also Dekster–Wegner, *Constant width and transnormality in spheres*, J. Geom. 56 (1996), 25–33, before novelty is claimed.
- Searched: web (three wordings, with 2025/2026); arXiv API (constant width + spherical, Lassak, lune + convex, double normals); Zenodo titles; hexagonmath.org
  (lassak, constant width, spherical convex, lune, double normal, supporting hemisphere, Dekster); OpenAlex, including its 17 works since 2024 citing the 2015 paper.
  Judged by titles and abstract snippets, none answers Problem 10. Han–Wu (arXiv:1905.09098) concerns constant diameter, as PROOF.md says.
- Not searched: MathSciNet, zbMATH, Google Scholar.

## 6. Suggested small edits (none affects validity)

1. §4 Step 2: say that twice differentiability of f at Y makes x a normal point, and that null sets correspond.
2. §4 Step 3: say that f_δ is smooth because SO(e^⊥) acts transitively on the unit sphere of e^⊥ (d ≥ 2), and that only (5), not the hypothesis, survives averaging.
3. §4 Step 4: say that Y ≠ 0 at contact vectors, since e is interior to D.
4. §5: say explicitly that Lemma 4 gives differentiability at the two ends of J.
5. §11: add the two Dekster references.
