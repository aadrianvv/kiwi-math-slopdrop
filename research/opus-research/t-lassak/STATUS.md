# Territory t-lassak: survey, dead ends, status

AI-generated research draft. It has not been peer reviewed. Started 25 December 2026.

State when the campaign was wound down: one question answered (../smoothreduced), nothing else proved. All other leads below are open and nothing was running at the end.

## Shortlist (one line each)
- Bezdek–Deza–Ye 2013, Question 7 (W. Kuperberg: fewest cubes of edge < 1 whose union contains the unit cube of R^n; conjecture n+1). n = 3 settled
  16 Dec 2026 (arXiv:2612.26604). Idea: small perturbations of the unit cube at separated scales give a finite "tropical" covering problem; look for a cover by n cubes in dimension 4, 5, ….
- Reduced polytopes in E^d, d ≥ 4: last lead, unfinished (section below).
- The remaining candidates were not worked on (last section).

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

## Reduced polytopes in E^d, d ≥ 4 (last lead; unfinished, nothing proved)
- Question: do they exist? Called open in arXiv:1701.08629 (Section 6, which gives an example with 12 vertices in E^3) and again in arXiv:2401.07831, p. 2. One web search and one arXiv search on 25 December 2026 showed no
  later answer; citing papers were not gone through. Related: Heil's conjecture (strictly convex reduced bodies in E^d have constant width) is claimed proved in arXiv:2612.11865 (December 2026; only its first pages were read).
- Working criterion: a polytope is reduced if every vertex is the only point of its support face in some direction of minimal width.
- One orbit of a cyclic group acting on R^4 (up to 23 points) and one orbit of A_4, S_4, A_5, dihedral groups or the Frobenius group of order 20: no example. The ratio of the smallest other width to the smallest vertex–facet
  width only approaches 1 from below. (One value above 1, for A_4 in R^3, is a rounding artefact at a centrally symmetric orbit.)
- Several orbits: scripts/reduced_search.py minimises, over orbits of a chosen symmetry group, the sum over orbits of (least vertex–facet width)/(minimal width) − 1, asking each vertex to beat the others by 3 %.
  In E^3 with the symmetry of the known example it reaches 0 to about 1e-8 within 40 seconds, also with [8,4,4] points. In E^4 it was given 60 seconds for each of 11 groups before it was stopped, and found no zero. Smallest values: 0.016 (D_3 wr 2, orbits 9+12)
  and 0.023 (order-24 group on R^2 + R^2, orbits 24+12). This is floating-point exploration with a tiny budget and is no evidence against existence. Log: scripts/reduced_search_4d.log.
- Sketch, not written out: in the flat limit (many vertices near a sphere) the problem has a periodic solution in every dimension, a product of one-dimensional ones; the difficulty is global. Bodies built from scaled copies of
  one lower-dimensional polytope along a profile fail to first order, because the vertices on the widest level have their feet too close to the axis.
- Best next step: run the search for longer on D_3 wr 2 and the order-24 group, then on the untested groups listed in the script. A zero could then be certified by interval Newton plus strict
  inequalities for all other facets of P − P, as arXiv:1701.08629 does in E^3 with Kantorovich's theorem.

## Not reached
Bianchi–Gruber Conjecture 2, Bianchi's cross covariogram problem, N(k,3) = 8, Bezdek–Deza–Ye 3 (S^4), 6 and 9: not worked on; no idea so far.
