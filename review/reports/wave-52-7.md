---
id: Wave 52.7
rank: 209
path: bijections-and-methods/wave-52-7-polygon-lattice-double-pyramids/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — triangle bijection is Kagey's (blog 2021; arXiv:2211.00186, 2022); square/hexagon counts classical (OEIS A002415, A000537); centered-grid values are OEIS A236770 without geometric meaning
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: One bijection (anchor, a−1, b) sends equilateral triangles, squares and regular hexagons in the triangular, square and centered hexagonal grids to the lattice points of (N−1)·J(P), the double pyramid over the base polygon, and the centered triangular grid with N layers has C(N+3,4)+7C(N+2,4)+C(N+1,4) equilateral triangles; correct, with the triangle bijection already published by Kagey.
---

## 1. Statement reviewed

For N lattice steps (n = N+1 points per side) and P ∈ {T, S, H} (unit triangle, square, hexagon in
lattice coordinates), J(P) = conv((P,0,0), e₃, e₄). Theorem A: the map polygon ↦ (anchor x, y, a−1, b)
is a bijection from equilateral triangles / squares / regular hexagons with vertices in the grid NP to
the lattice points of (N−1)J(P). Theorem B: the centered triangular grid with N layers (origin plus the
points on the concentric triangles of radii 1..N, Kagey's centered 3-gon) contains
C(N+3,4) + 7C(N+2,4) + C(N+1,4) equilateral triangles (any orientation).

Source: Kagey, Problem 66 (page opened): "Is there a combinatorial explanation for why these numbers
relate to 4-dimensional polytopes?" with the three sum formulas; related questions: hyperbolic
generalization (not addressed, said so) and "How many triangles are on the 'centered triangular
number' grid?" (answered for equilateral triangles, the reading the context implies). The header scope
line is accurate.

## 2. Correctness

Read in full: the three normal forms (uniqueness of the representative (a,b) with a ≥ 1, b ≥ 0; anchor
ranges (N−k)P), the slice description of (N−1)J(P), and all of Theorem B:
- ambient-triangle map z ↦ (z−N)/(ζ²−1) sends N, Nζ², Nζ⁴ to 0, N, Nζ (ζ²+1 = ζ) ✓; |ζ²−1|² = 3, index 3 ✓;
- allowed points in scaled barycentrics i ≡ j ≡ k (mod 3) ✓; d − σd = (a, b−a, −b) all congruent iff
  a + b ≡ 0 (mod 3) ✓; translation counts C(N−r+2,2)+C(N−r+1,2)+C(N−r,2) for a ≡ 0 and 3C(N−r+1,2)
  otherwise ✓; the r-sum gives the stated binomial expression ✓.
Coherence only: the hexagon "center is a lattice point" step (correct: ζ−1 = ζ² is a unit).

## 3. Edge cases and hypotheses

N = 1 gives 1,1,1,1 ✓ (script). Conventions n = N+1 are stated and match the source's indices.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Kagey, Problem 66 page; blog 2021-04-05 | question; triangle bijection credit | opened |
| Kagey, arXiv:2211.00186 (added) | triangle bijection (published form) | arXiv metadata and abstract |
| OEIS A000332, A002415, A051602, A000537, A236770 (added) | classical counts; same numbers as Theorem B | A000332/A002415/A000537/A236770 entries opened via OEIS JSON; A051602 not opened |
| MSE 4082065 (Kagey, 2021) | context (k-gons in centered n-gons) | opened via SE API; no answers |

## 5. Prior work

Queries: OEIS `1,12,51,145,330` (→ A236770 only), `"centered triangular" equilateral triangles`,
`equilateral triangles "centered triangle"` (nothing relevant), comments of A000332/A002415/A000537/
A011779/A008893; arXiv `abs:"equilateral triangles" AND abs:"triangular grid"` (→ Kagey 2211.00186),
`abs:"regular polygons" AND abs:lattice AND abs:bijection`, `abs:"centered triangular"`,
`abs:"squares" AND abs:"grid" AND abs:"pyramidal"`; Zenodo `description:Kagey` (14, none on Problem 66),
`"Problem 66" AND Kagey`, `description:"centered triangular" AND description:equilateral`,
`"double pyramid" AND …`, `description:"4-dimensional pyramid" AND description:squares` (0); MSE
4082065. Findings: the triangle bijection is Kagey's (2021 applet, 2022 arXiv proof without words);
square/hexagon counts and the bounding-box argument are classical; the centered numbers are A236770 but
only as a formula. No work found identifying the polytopes as J(P) with a common bijection, or counting
triangles in the centered triangular grid. Class NEW-EXTENSION (extends Kagey's triangle bijection).

## 6. Reproducibility

`python3 -I checks/check_double_pyramids.py` from a clean worktree: exit 0, 0.47 s, output rows
N = 1..10, last line `10 715 1210 3025 4510`. Code read: independent brute force over vertex pairs with
exact integer rotations in the 60° and 90° bases, all four grids, compares with the closed forms and the
centered-grid size. SANITY-ONLY. Reproducibility paragraph added to the proof.

## 7. Changes made

- b4cb470 [Wave 52.7] Credit Kagey's arXiv proof and OEIS entries; document replay
- (this report) [Wave 52.7] Add review report

## 8. Open gaps and coordinator requests

None. Optional `catalog.tsv` credit text: "Credits Kagey (blog 5 Apr 2021; arXiv:2211.00186) for the triangle-grid bijection to 4-element subsets; square and hexagon counts classical (OEIS A002415, A000537); centered-grid values coincide with OEIS A236770 (formula only). Retained: the common double-pyramid bijection and the centered-grid count." Rank 209 reasonable.
