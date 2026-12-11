# Wave 4.5: quantitative multicolored Sperner bounds

With the pinned mathlib cache installed, run from the repository root:

```sh
bash formalization/replays/check-wave4-5-sperner-diameter.sh
```

[GeometricBound](KiwiLean/Wave4_5SpernerSupport/GeometricBound.lean) checks the
weighted diameter inequality and its mesh bound for geometric triangulations.
The proof derives the signed-volume identity from the simplicial complex:
it does not take cancellation or a signed facet ledger as an assumption.
It uses the Euclidean metric on the simplex's affine chart.

[KuhnGrid](KiwiLean/Wave4_5SpernerSupport/KuhnGrid.lean) constructs the
actual normalized Section 6 lattice grid. It sorts cumulative coordinates in
each unit cube, uses integer threshold rounding to prove that subfaces
intersect in common faces, and proves exact coverage of the simplex. The
vertices are exactly the points whose barycentric coordinates become
integers when multiplied by q.
Adjacent differences give the mesh bound without an assumed
coordinate-spread certificate.

[KuhnBounds](KiwiLean/Wave4_5SpernerSupport/KuhnBounds.lean) proves the
two-sided order bound on this grid. Write d = k − 1 and r = j − 1.
For every q ≥ 1 and every admissible labeling, the number of cells with at
least j colors is at least

```math
\frac{\sqrt{d+1}}{(\sqrt{2})^r(2\sqrt{d+1})^{d-r}}\,q^{d-r}.
```

The first-positive-coordinate labeling attains at most d! q^(d−r) such
cells: seeing a color of index at least r forces the first r cumulative
base coordinates of the cell's unit box to be zero. The remaining d−r
base coordinates and a permutation determine the cell.

This checks the ranked asymptotic claim including the matching order for
the source grid. It does not determine the exact finite-q minimum or the
optimal leading constant. The separate written upper-bound observation
for general fine meshes with a uniform lower cell-volume bound is not
needed for the concrete grid and has not been formalized. The executable
replay checks Lean source, not a certificate from an external solver.
