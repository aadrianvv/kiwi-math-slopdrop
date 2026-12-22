# Top-50 Lean campaign — first checkpoint

This branch is based on main at 599de54be21a926a3613b4e5b1cf1d25bccc0786. It preserves checked proof components; **S0001 is now fully Lean verified and published on main.** The remaining entries are partial checkpoints; do not infer a new whole-row completion badge. The latest exact rank and full-status data remain on main.

| ID (rank at launch) | Checked work | Remaining end-to-end obligations |
|---|---|---|
| S0001 (#8) | **Complete**, [signed-generator endpoint](KiwiLean/S0001/MeetingFinal.lean), actual killed survival integrals and [directed-cycle sharpness](KiwiLean/S0001/CutCycle.lean). Stronger bound M≤40(n−1)H. | Published on main in [b913baa](https://github.com/aadrianvv/kiwi-math-slopdrop/commit/b913baaeeea021473c4c21906bf9faac3aaa361d) after 48-module cold replay. |
| R412 (#20) | Executable finite shape catalogue and exact typed record inclusion, incidence restoration and connected-component labels. | Metric/LP code realization, exact search coverage, solver and bit-time theorem. |
| S0006 (#27) | **Full lead theorem** [StandardEuclidean.lean](KiwiLean/S0006/StandardEuclidean.lean), cold-replayed, and **full fixed-dimensional companion** [FixedComplete.lean](KiwiLean/S0006/FixedComplete.lean), including a positive continuous Lipschitz radial function. Both are actual Euclidean volume statements. | Proportional-dimensional sections and the exact crossover remain. The inverse chi-radius comparison in the crossover manuscript was repaired and documented on [main](https://github.com/aadrianvv/kiwi-math-slopdrop/commit/ae82be22431cafa689b21cef83909f25d7e8bd71); no whole-row badge. |
| S0007 (#31) | Rational barbell objective and certified algebraic strict improvements within the balanced regime. | Exact barbell parameter optimum for all n≥1,000,000 now checked; classification of arbitrary graph maximizers remains. |
| R418 (#46) | Finite connected-patch compression, twisted Burnside count, tuple and set assembly. | Transfer/anchored shuffles, external model-theory classification and full exponential-limit proof. |

All new Lean sources committed here are individually checked on the pinned Lean 4.35.0/mathlib version, warning-as-error and --error=hasSorry; partial theorems retain their actual hypotheses. S0001 and the S0006 lead have full cold replays; other partial components have individual strict replays. Main's only promoted badge so far is S0001 (#8).

Additional checked partials: S0002 (Fourier/Jacobi finite-mode minimization and exact grid margin/certificate weights), S0004 (Minkowski additivity of actual chain polytopes, polynomial strictness, clustered simplex volume limit), R411 (analytic coefficient identity, two-sided Laplace-jet squeeze, and exact 40 low-order spline comparisons), P26a (graded-pencil identities). S0007 now also has a genuine connected network resistance model and edge-addition update.
