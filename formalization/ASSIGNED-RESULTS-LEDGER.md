# Assigned formalization ledger

Branch: `vibe/formalize-ranked-results-292ddc`
Started: 2026-12-23T11:17:57Z
Repository: `aadrianvv/kiwi-math-slopdrop` at `2f320f89`
Toolchain: Lean/Lake 4.35.0, with the pinned mathlib revision and module cache.

## Verification rule

A result is marked ✅ only when the complete ranked scope in `integration/ranking.tsv` is proved, the strict replay succeeds with warnings as errors, and every printed axiom report contains only `propext`, `Classical.choice`, and `Quot.sound`. Partial modules are marked 🟡 and are not counted as closures. No external computation or published theorem is an unstated Lean premise.

## Running status

| # | Entry | Rank | Status | Verified progress and outstanding obligations |
|---:|---|---:|:---:|---|
| 01 | S0256 | 676 | deferred | Scope reviewed. Requires the actual sign-real radius, determinant/P-matrix estimate, Hadamard inequality, operator norms, the global two-matrix bound, and sharpness. No Lean closure claimed. |
| 02 | S0333 | 451 | deferred | Scope reviewed. Requires the explicit downward chains, every raw cut, absorption-time lower bounds, κ≤6 and the √n family, plus the general n^η family. No Lean closure claimed. |
| 03 | S0512 | 723 | deferred | Scope reviewed. Requires calibrated random forecasts, all nonlinear/affine/flat regimes and endpoints, optimal finite attaining laws, and both directions of every formula. No Lean closure claimed. |
| 04 | S0282 | 181 | deferred | Scope reviewed. Requires the weighted pair-mass limit, thin sumset bound, progression-free A and S, and every fixed ε<1 and δ>0. No Lean closure claimed. |
| 05 | R200 | 583 | deferred | Scope reviewed. Requires both n^(1/3) bounds for the actual IID minimum, including the explicit sampling law and the three-permutation lower-bound argument. No Lean closure claimed. |
| 06 | S0605 | 860 | deferred | Scope reviewed. Requires simple disjoint intensity-one stationary jointly ergodic processes and the closed-segment obstruction for every matching. No Lean closure claimed. |
| 07 | S0125 | 836 | deferred | Scope reviewed. Requires the general simple nonsymmetric 2-design family, all finite abelian coefficient groups, the linear integral lower bound, and the explicit 62-point 5-flow counterexample. No Lean closure claimed. |
| 08 | S0410 | 677 | partial; remaining scope deferred | 🟡 verified partial, not a closure: `low_pure`, `high_pure`, and `mid_not_pure` are proved. The deterministic 231-chunk kernel certificate covers all 341,055 ordered quartets, with at most 1,999 quartets per chunk. Strict cold replay and the allowed-axiom audit passed. The arbitrary-field level/type-four companion and codimension-one/two interval properties required for first failing codimension exactly three remain unformalized; see `S0410-SCOPE.md`. |
| 09 | S0270 | 409 | pending | Full diffuse-trace partition theorem on every finite connected simple graph, with all mass, block-size, and target-fraction quantifiers. |
| 10 | S0160 | 406 | pending | Actual continuous-time averaging process, expected Dirichlet energy ≤11/t times initial variance for arbitrary rates, sharp t^-1 order, and generalized contraction update. |
| 11 | S0218 | 401 | pending | Automatic transitive parallelism and unique completion for every fixed c<1 and all sufficiently large q through deficit c q^(2/3). |
| 12 | S0689 | 888 | pending | Every admissible cyclic norm completion: total separation, small inductive dimension exactly one, dense small cyclic generators, and factorial diameter one. |
| 13 | S0580 | 842 | pending | Complete stationary hitting-time approximation/dependence scope, including QSD, rate and amplitude, TV/W1 errors, reversible δlog(1/δ), sharpness, and maximal correlation. |
| 14 | R565 | 559 | pending | Strictness at every h≥2 for actual infinite exact additive-complement factors and asymptotic counting products. |
| 15 | S0260 | 777 | pending | Both unique-minimum-cutset characterizations, 2-bridged diameter≤4 host, two components, and the convex bridged iff characterization. |
| 16 | S0632 | 993 | pending | Actual planar angular-region representation iff n≤4, including B5 exclusion, all larger n, and constructions through B4. |
| 17 | S0792 | 927 | pending | Equal-width strip minor rigidity and exponentially large antichains at every odd prime end degree p≥5. |
| 18 | P27a | 107 | pending | Public chapter alias P27a is stable row R435 (tied with R436/P27b). Requires strong entirety of the actual orbit-algebra quotient by every nonzero invariant linear form in the no-finite-orbit setting and the converse. |
| 19 | S0025 | 66 | pending | Full planar H/M dichotomy, exact exceptional T_b classes, all-polygons extension, and exact exceptional SOS criterion and length as recorded in the ranked row. |
| 20 | S0696 | 951 | pending | Every large order and every orientable/nonorientable genus with the claimed quantitative edge/vertex bounds and cyclic neighborhoods/flag triangulations. |

## Compute log

- 2026-12-23: installed the pinned Lean toolchain; fetched the pinned dependencies and 906 mathlib cache files; `lake env lean -DwarningAsError=true Smoke.lean` passed with only standard axioms.
- Read all 20 assigned manuscripts and the canonical ranked rows before editing. No other research or formalization branch was consulted.
- Exact rational replay of the proposed S0410 quotient confirmed ranks `(1,3,6,10,15,21,23,18,10,4)` in degrees 0–9, zero above degree 9, and full left rank in every complementary multiplication pairing. This is derivation evidence only; Lean kernel verification is still required.
- S0410 checkpoint: strict builds passed for `Basic`, `Endpoints`, `Masks`, `Normalize`, and `CensusDef`. The axiom audit for both endpoints, the semantic profile bridge, all four mask tables, the fast-profile bridge, forced degree nine, and four-facet cardinality reported only `propext`, `Classical.choice`, and `Quot.sound`.
- The monolithic S0410 census was OOM-killed at 31 seconds (exit 137) under the 4 GB cgroup limit before producing a Lean error. A 24,804-quartet first-index batch was also OOM-killed at 55 seconds after reordering. No Lean error was produced in either case.
- S0410 checkpoint `606e4829`: strict builds and axiom audits passed for the literal facet table, fast popcount bridge, full-coverage/profile equivalence, ordered quartet normalization, and a fixed-pair kernel batch. Reordering the exact filters by surviving quartet counts reduced that batch from 20 seconds to 7 seconds.
- S0410 checkpoint `0a40b0f2`: `mid_not_pure_of_chunkCensus` compiled with warnings as errors and reported only `propext`, `Classical.choice`, and `Quot.sound`. Thus every mathematical step from the aggregate Boolean certificate to midpoint exclusion is checked independently of the unfinished chunk replay.
- Exact external derivation measured successive survivor counts 341,055 → 1,913 → 402 → 24 → 0 for the reordered filters h₅=21, h₇=18, h₈=10, h₆=23. These counts guided partitioning but are not Lean premises. A 5,204-quartet test certificate passed in 15 seconds with sampled Lean RSS about 2.9 GB; generated chunks are capped at 1,999 quartets and built two at a time under the 4 GB cgroup limit.
- S0410 checkpoint `21148a21`: all 231 warm chunk builds passed in about 17 minutes 30 seconds with two workers. The aggregate `chunkCensus_certified` and `mid_not_pure` then compiled, with only allowed axioms. The independent cold replay `S0410_JOBS=2 ./replays/check-s0410.sh` passed all 243 module checks in about 10 minutes 35 seconds, including source hashes, warnings as errors, `--error=hasSorry`, and the final axiom audit. Generator idempotence also passed.

## Closure log

No ranked result is marked closed yet.
