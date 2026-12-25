# Territory t-lassak: survey, dead ends, status

AI-generated research draft. It has not been peer reviewed. Started 25 December 2026.

## Shortlist (one line each)
- Bezdek–Deza–Ye 2013, Question 7 (W. Kuperberg: fewest cubes of edge < 1 whose union contains the unit cube of R^n; conjecture n+1). n = 3 settled
  16 Dec 2026 (arXiv:2612.26604). Idea: small perturbations of the unit cube at separated scales give a finite "tropical" covering problem; look for a cover by n cubes in dimension 4, 5, ….
- Bezdek–Deza–Ye 2 (planks), 3 (S^4), 6, 9: to be judged.
- Bianchi–Gruber Conjecture 2; Bianchi cross covariogram; N(k,3)=8: to be judged.

## Settled elsewhere (found while surveying)
- Bezdek–Deza–Ye Question 2 (most volume of a ball covered by planks of total width < 2: the central plank): proved in arXiv:2607.27483 (Bakaev–Polyanskii, July 2026), all dimensions,
  with uniqueness. (Rederived here in ten lines before the paper was found: Bang's sign choice is an injective piecewise translation, so the uncovered volume is at least that of
  the intersection of the balls B − Σ±t_iu_i, and Brunn–Minkowski compares it with a lens.) The paper's Conjecture 1 (same for every convex body in R^d) is open for d ≥ 3.
- Bezdek–Deza–Ye Question 7 in dimension 3: arXiv:2612.26604.

## Question 7 in dimensions ≥ 4 (left, not solved)
- Hierarchically small rotations of the unit cube cover x unless some coordinate i with x_i near its "bad" end has a parent coordinate not at the prescribed end.
  Annealing over this finite model finds none by d "cubes" for d = 2, 3, 4 (one or two scales for d = 4), and finds covers by d+1 for d = 2, 3; so no sign that fewer than d+1 suffice. A counting argument (sketch, not written out) gives at least d+1 for star-shaped trees in this model.
- Obstruction to a proof: the first-order version (every boundary point of the cube should have one of d infinitesimal isometries pointing strictly inward) does not contain the Prince-Rupert-type cubes, and one small cube can contain a whole facet, so induction on facets breaks.
- arXiv:2607.27483, Conjecture 1 for bodies in R^3 and higher: no proof, no counterexample. Sketch only: two crossing planks with at most three nonempty uncovered pieces look improvable (first-order variation plus Brunn–Minkowski, equality cases not checked);
  with four pieces the first-order conditions need not be compatible. Limits checked by hand (thin planks; planks nearly covering a pyramid with minimal width equal to its altitude) are consistent with the
  conjecture, often with equality. A crude numerical search over log-concave and concave planar densities, two crossed planks against one, found no violation (smallest ratio of uncovered masses 1.008 to 1.03).

## Result written up
- **Lassak, arXiv:2306.04412v4, p. 11: is every smooth reduced body in H^d of constant width? Yes.** See ../smoothreduced/PROOF.md.

## Small observation, not written up separately: a printed conjecture that fails as stated
- M. Lassak, arXiv:2210.16150 (*The centroid Banach–Mazur distance between the parallelogram and the triangle*), p. 7: "The author conjectures that for every planar convex body C and an arbitrary inscribed triangle Δ
  with the common centroid we have C ⊂ 4Δ." This is false, and no constant works: C = conv{(0,2), (−3,−1), (3,−1)} and Δ_e = conv{(0,2), (−e,−1), (e,−1)}, 0 < e < 3, have centroid (0,0) and the vertices of Δ_e are on the
  boundary of C. At height −1 the triangle λΔ_e has half-width e(2λ+1)/3, so (3,−1) ∈ λΔ_e only if λ ≥ (9/e − 1)/2, which exceeds 4 for e < 1. Possibly at most one vertex per side, or a suitable
  instead of an arbitrary triangle, was meant. The journal version was not read.

## Not reached
Bianchi–Gruber Conjecture 2, Bianchi's cross covariogram problem, N(k,3) = 8, Bezdek–Deza–Ye 3 (S^4), 6 and 9: not worked on; no idea so far. Lassak's reduced-body question on polytopes in E^d, d > 3, was noted
(arXiv:2401.07831, p. 2 calls it open) but its literature was not checked.
