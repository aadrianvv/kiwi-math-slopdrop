# Referee report on `lassakproj` (plane projections of reduced bodies)

*AI-generated internal review. It is not a substitute for peer review.*

## Verdict

- **Theorem, d = 3 (all plane projections have diameter > 1.45): correct.** No gap found.
- **Theorem, d ≥ 4 (all plane projections have diameter > √2): correct.** No gap found. The proof gives existence for all sufficiently small b, by compactness, with no explicit b and no explicit margin. PROOF.md says so.
- **"Lassak's suggestion is disproved": not established as an attribution.** I could not see p. 559 or any restatement of the question. What is refuted is statement (S_d) as reported in this repository's earlier note. The words "as reported" must stay in every summary until somebody reads p. 559.

No mathematical correction is required. Suggested edits are at the end.

## 1. The source wording

**Not established.** What I could read:

| Source | What it says | Mentions projections? |
|---|---|---|
| Abstract of the 2003 paper (publisher page) | Planar reduced bodies lie in a disk of radius (√2/2)Δ. "For d ≥ 3, an analogous property is not true because we can construct reduced bodies of thickness 1 and of arbitrarily large diameter." | no |
| zbMATH review 1033.52002 (F. Fodor) | Disk theorem, the polygon bound (2/3)Δ, unbounded diameter/thickness for d ≥ 3 | no |
| Lassak, *Area of reduced polygons* (2005) | For every d ≥ 3 there are reduced bodies of given thickness and arbitrarily large finite diameter | no |
| Lassak, *Spherical geometry – a survey*, arXiv:2012.13652 | Repeats the unbounded-diameter fact and asks the analogue on S^d | no |

**Not reachable:** p. 559 (publisher paywall; ResearchGate returns 403); Lassak–Martini 2011 (ScienceDirect returns 403, zbMATH withholds its review text, CORE gave nothing); full text of Lassak–Martini 2014 (preview only); Fabińska 2009 (the server did not return the PDF); the Wayback Machine index (empty answers). I had no access to MathSciNet. The projection question is therefore known here only through one sentence of the earlier note, which paraphrases and does not quote.

**What the theorem does under each plausible reading** (Δ is the thickness of the body itself unless stated):

| Reading | Result |
|---|---|
| Some 2-plane projection has diameter ≤ √2Δ(R) | refuted, every d ≥ 3 |
| Every 2-plane projection has diameter ≤ √2Δ(R) | refuted (already false by the unbounded-diameter fact) |
| Some 2-plane projection lies in a disk of radius (√2/2)Δ(R) | refuted (such a disk has diameter √2Δ) |
| Some projection onto a hyperplane has diameter ≤ √2Δ(R) | refuted (project further to a 2-plane) |
| The same statements asked only for d = 3 | refuted |
| Some 2-plane projection has diameter ≤ √2 times **its own** thickness | **not refuted**: Δ(P_E R) can exceed Δ(R) |
| Some 2-plane projection has diameter ≤ c·Δ(R) for some absolute c | not refuted; true with c = (1+√5)/2 by the earlier note |
| Restricted to reduced **polytopes** | **not refuted**: K comes from Zorn's lemma and is not shown to be a polytope |
| Restricted to **strictly convex** bodies | not refuted, and true: a strictly convex reduced body has constant width (Heil's question; zbMATH 0598.52002), so every projection has diameter Δ |

## 2. Consistency with known results

- **Earlier note, upper bound (1+√5)/2.** I rechecked both cases of its proof (the two-strip estimate, the corner squares, the altitude bound and the crossing point c = √5 − 2) and found no error. I took its cited chord theorem of Lassak–Martini as given.
- **No conflict.** For the d = 3 body with b = 5472/26569, the note's three-strip argument bounds the projection along (1,1,1) by 2/√(1.5(1+b)) ≈ 1.487, up to an error that tends to 0 with the tilt. The proved lower bound is 1.45 and the true minimum for P₀ is about 1.462. At b = 0.226 the same bound is about 1.475, against the author's numerical 1.4735. The two results fit closely.
- **√2 under consistent orientation.** K cannot satisfy that hypothesis, since it violates the conclusion. This is an inference, not a direct check: PROOF.md, Remark 1 says the three obtuse normals "are" the inconsistent case, but the hypothesis concerns a chosen maximally separated pair among all minimal normals of the unknown body K.
- **Planar theorem.** No conflict: a projection of a reduced body need not be reduced.
- **Existence of a reduced subbody of equal thickness** is proved in Lemma 1(c), so no citation is needed.

## 3. Step-by-step check

I rederived every step.

- **Lemma 1.** Correct.
  - (a) The maximum ½ of x·a_j on K_θ is attained only at p_j: T_θ gives at most ½ − θ and the other p_i at most ½ − 2ρ.
  - (b) Near ±a_j the two points p_j and q_j − ρe give width ≥ cos φ + ρ sin φ ≥ 1 for tan(φ/2) ≤ ρ. Since D_j ⊂ T_θ for all θ < ρ, the angle does not depend on θ. Away from all ±a_j, u/2 is interior to S, so h_S ≥ ½ + ζ by compactness, and (1 − 2θ)S ⊂ T_θ finishes it.
  - (c), (d) A thickness-1 subbody must have width ≥ 1 in direction a_j in particular. Losing p_j makes h(a_j) < ½ while h(−a_j) ≤ ½, so the width in that one direction drops below 1. The minimum over all directions causes no difficulty.
- **Lemma 2.** Correct. All y_r are exactly orthogonal to a_i and n_i, hence to every a_{i,s}. The same-index gap is ½(1 − cos((r−s)δ)) > 0. The different-index gap is √δ(1−b)/2 − Cδ > 0 for small δ. The inequalities are strict for both p and p − a.
- **Corollary 3.** Correct: compactness gives a margin before the points are moved.
- **Section 3.** All identities and all decimal inequalities check, and cases A and B are exhaustive.
- **Section 4.** Formula (3), Steps 1–3 and the three balanced distributions are correct. The passage to a strict inequality is sound: it is a contradiction argument along b_n → 0 with constants depending only on d. No derivative or explicit threshold is claimed. An equivalent linear program for the last step has value 2 for every pair {g,h} and d = 4,…,9. This predicts min diam ≈ √2 + b/√2, and the numerics agree (slope 0.698 at b = 0.003).

## 4. Independent computations

`check_d3.py` (exact except the lines marked float; about two minutes on the shared machine; last line `DONE`):

- **Projection bound.** An exact rational covering of the sphere of projection directions with Lipschitz bounds, over all 66 pairs, proves that every plane projection of P₀ has diameter > 1.45, and also > 1.46.
- **Own explicit system.** 12 rational unit vectors and 12 rational points different from the author's satisfy (L) exactly (smallest gap 1.28·10⁻⁶). The same covering proves that every plane projection of these 12 points has squared diameter > 2.001.
- **Own polytope K_θ, θ = 1/2000000** (50 vertices, exact rational). I tested every normal that is a cross product of two vertex differences (749,700 pairs). These include all facet normals and all edge–edge normals, so they decide the minimal width. No normal has width below 1, and the only ones with width exactly 1 are the 12 locked directions. So Δ(K_θ) = 1 exactly.
- **Deleting a locked point** p_j lowers the width in direction a_j to 1 − θ, for each of the 12 points.
- With θ = 10⁻⁵, larger than the gap in (L), the thickness falls below 1. This is expected and shows that the requirement θ < ρ is really needed.

Together with Lemma 1(c),(d) this gives a second proof for d = 3 with constant √2.001, using a concrete K_θ in place of the asymptotic parts of Lemmas 1 and 2.

`check_dn.py` (floating point; about 30 seconds; last line `DONE`): the linear program above, and min over planes of diam P_E P₀. The values are 1.42098 (b = 0.01) and 1.45237 (b = 0.1) for d = 4, 5 and 6; d = 4 and 5 agree with the author's figures.

`verify.py` was rerun from a copy: all assertions pass, last line `DONE`. Its part 3 also shows thickness below 1 for θ = 10⁻³ and 10⁻⁴. That is harmless, because those θ exceed the gap.

## 5. Priority

No earlier proof, disproof or restatement of the projection question was found.

- **Searched:** web search (including "2026", Zenodo and hexagonmath in the query), arXiv listings, Zenodo (no records for "reduced convex body/bodies"), the hexagonmath.org front page only, zbMATH Open, Crossref, and the OpenAlex and Semantic Scholar citation lists of the 2003 paper and the 2011 survey.
- **Text-searched for "projection"**, no relevant hit: arXiv:1605.06791, 1701.08629, 1806.04246, 1811.02487, 2012.13652, 2307.09429, 2401.07831, 2409.07036, 2606.28612, 2612.11865.
- **Weak point:** the 2011 and 2014 surveys contain problem lists that I could not read. If the question was restated or answered there, this search would have missed it.

## 6. Suggested edits to PROOF.md

1. Put the verdict as "DISPROVED: statement (S_d) as reported in the repository note; printed wording not verified".
2. Add to the caveat the two readings that are not covered: diameter relative to the projection's own thickness, and reduced polytopes.
3. Remark 1: replace "which is the inconsistent case" by "so the consistent-orientation hypothesis must fail for K".

## 7. Not checked

- The printed text of p. 559 and of both surveys.
- The Lassak–Martini chord theorem used by the earlier note (the counterexample does not use it).
- An explicit b, or a rigorous numerical bound, for d ≥ 4.
