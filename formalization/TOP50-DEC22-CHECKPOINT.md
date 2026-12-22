# Top-50 Lean campaign — first checkpoint

This branch is based on main at 599de54be21a926a3613b4e5b1cf1d25bccc0786. It preserves checked proof components; **none of the entries below is yet fully Lean verified**. Do not infer a new completion badge from this checkpoint. The latest exact rank and full-status data remain on main.

| ID (rank at launch) | Checked work | Remaining end-to-end obligations |
|---|---|---|
| S0001 (#8) | Finite Dirichlet maximum principle and unique Poisson solution; signed rate generator and irreducibility; positive invariant mass; reversible hitting-time bound improved to 2(n−1)H; Green symmetry, trace bound and Poincaré gap; exact uniformization survival series for single and set targets and independent-pair diagonal; stationary finite collision/TV/block bounds; SPD Lyapunov trace bound, differential smoothing, matrix-exponential semigroup integration under explicit decay hypotheses. | Weighted semigroup collision and TV mixing are now checked, including the actual shifted Gram integral and pair-product heat. Finite grid moment and comparison modules are checked; the last continuous-grid limiting bridge and exact signed-generator assembly remain. |
| R412 (#20) | Executable finite shape catalogue and exact typed record inclusion, incidence restoration and connected-component labels. | Metric/LP code realization, exact search coverage, solver and bit-time theorem. |
| S0006 (#27) | **Full lead theorem** [Complete.lean](KiwiLean/S0006/Complete.lean): actual n-dimensional Euclidean L²-product witness, analytic regular boundary, symmetry, zero centroid, ≥1/10 relative distance from every compact convex competitor and exponential failure-probability bounds for actual iid central and affine tests. | The ranking row also contains proportional-dimensional sections, exact crossover and fixed-dimensional linear-bound failure. These companions are still open in Lean; the full-row badge is not promoted. |
| S0007 (#31) | Rational barbell objective and certified algebraic strict improvements within the balanced regime. | Exact barbell parameter optimum for all n≥1,000,000 now checked; classification of arbitrary graph maximizers remains. |
| R418 (#46) | Finite connected-patch compression, twisted Burnside count, tuple and set assembly. | Transfer/anchored shuffles, external model-theory classification and full exponential-limit proof. |

All new Lean sources committed here are individually checked on the pinned Lean 4.35.0/mathlib version, warning-as-error and --error=hasSorry; partial theorems retain their actual hypotheses. They are not yet all cold-replayed together. The original source documents and main's status badges are unmodified.

Additional checked partials: S0002 (Fourier/Jacobi finite-mode minimization and exact grid margin/certificate weights), S0004 (Minkowski additivity of actual chain polytopes and polynomial strictness), R411 (analytic coefficient identity and two-sided Laplace-jet squeeze).
