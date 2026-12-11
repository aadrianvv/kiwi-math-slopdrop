# Wave 4.5: weighted Sperner diameter for geometric triangulations

From `formalization/`, run:

```sh
lake build KiwiLean.Wave4_5SpernerSupport.GeometricBound
lake env lean -DwarningAsError=true KiwiLean/Wave4_5SpernerSupport/GeometricIncidence.lean
lake env lean -DwarningAsError=true KiwiLean/Wave4_5SpernerSupport/GeometricLedger.lean
lake env lean -DwarningAsError=true KiwiLean/Wave4_5SpernerSupport/GeometricBound.lean
```

The previous proof started from a supplied signed facet ledger. The new
`geometric_facet_ledger` builds it from a finite geometric simplicial complex
triangulating the full simplex in its affine chart. It proves top-cell
coverage, uniqueness on each interior facet side, the boundary trace
recursion, and the agreement of ordered incidences and determinant signs.

`geometric_sperner_weighted_diameter` proves the sharp determinant-weighted
inequality for every such subdivision and each permissible number of colors.
`geometric_sperner_mesh_q` is the quantitative lower bound for arbitrary
mesh at most M/q. The Euclidean specialization
`geometric_sperner_grid_lower_bound` checks the actual metric, the outer
diameter bound √2, and the cell mesh bound 2√(d+1)/q from the source's
pairwise coordinate spread bound. The volume-form constant is proved
positive. No externally replayed finite search enters these theorems.

The Section 6 combinatorial definition and its coordinate-spread statement
are not independently formalized. The rank lower bound here uses that
coordinate bound explicitly; the separate equal-volume-grid upper bound
and the closed-form √(d+1) evaluation of the simplex determinant remain
outside the checked scope. This update does not claim an exact finite minimum
or change the whole-entry badge.
