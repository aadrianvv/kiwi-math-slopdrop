# S0282 formalization scope

Status: ✅ full ranked closure. `s0282_ranked_closure` proves the complete statement in `integration/ranking.tsv`, including both progression-free sets, `S ⊆ A+A`, unbounded `n`, the explicit exponential thinning bound, weighted mass tending to one, and every fixed-`ε`/`δ` counterexample form.

## Final ranked closure

`KiwiLean/S0282/Closure.lean` proves `s0282_ranked_closure` with witnesses `seqA` and `seqS`. For every `k`, both sets are finite subsets of `ℤ`, every three-term equation in either set is constant, and `seqS k ⊆ seqA k + seqA k`. The theorem also proves:

```text
Tendsto (fun k => (seqA k).card) atTop atTop
Tendsto (fun k => integerWeightedMass (seqA k) (seqS k) / (seqA k).card^2) atTop (nhds 1)
|seqA k + seqA k| ≤ (seqA k).card * exp(12 log 5 * (log n_k / log log n_k)).
```

Here `integerWeightedMass` is literally the sum over `s ∈ S` of the number of ordered pairs in `A × A` with sum `s`, so the normalized mass is the ranked weighted representation count, not an unweighted substitute. The exponential bound holds for every `k` with the positive explicit constant `12 log 5`, which is stronger than the requested unspecified `O` constant.

`seqMass_eventually_gt` proves eventual mass above every `ε < 1`. `seq_sumset_rpow_eventually` proves eventual `|A+A| ≤ n^(1+δ)` for every `δ > 0`, and `seq_counterexample_eventually` packages both conclusions. Thus the claimed fixed-target/fixed-doubling-exponent counterexamples are also checked. No bounded-doubling claim is made.

## Checked statements

`KiwiLean/S0282/Geometry.lean` works in an arbitrary real inner-product space.

- `constant_of_sphere_threeAP` proves that if `x`, `u`, and `z` have the same squared norm and `x+z = 2 • u`, then `x=u` and `u=z`. Thus a round sphere contains no nonconstant three-term arithmetic progression.
- `two_norm_step_sq_le_four_width` proves that whenever `u-h`, `u`, and `u+h` lie in a shell defined by `|‖x‖²-C| ≤ w`, the step satisfies `2‖h‖² ≤ 4w`. This is the exact parallelogram obstruction used for the manuscript’s thin shell.

The proofs use mathlib’s parallelogram law directly and make no finite-dimensional or coordinate assumptions.

`KiwiLean/S0282/Embedding.lean` formalizes the deterministic no-carry integer conversion. For base `8m+1`, it defines `embed m x = ∑ j, x j * (8m+1)^j` and shifted natural digits `x j + 4m`. On the full box `|x j| ≤ 4m`, it proves the shifted-digit `ofDigits` formula, the digit bound `x j + 4m < 8m+1`, and injectivity of `embed` using `Nat.ofDigits_inj_of_len_eq`. It also proves additivity, compatibility with doubling, reflection of a three-term equation when both sides remain in the box, and preservation in the forward direction.

`KiwiLean/S0282/Syndrome.lean` defines modular syndromes, Hamming weight, `NoShortKernel`, integer Euclidean vectors, and shells. It proves that a nonzero integer with `|z| < q` remains nonzero in `ZMod q`, that modular weight is at most integer weight, and that integer weight is at most squared Euclidean norm. `eq_zero_of_shell_threeAP_of_noShortKernel` then proves the key deterministic obstruction: for adjacent same-syndrome shell points `u` and `u+h`, the kernel condition gives `2w < ‖h‖²` when `t = 2w`, contradicting the shell bound `2‖h‖² ≤ 4w` unless `h = 0`.

`KiwiLean/S0282/Progressions.lean` adds the sum-box hypotheses needed by the no-carry map. `constant_of_embedded_shell_threeAP` proves that every equation `embed m x + embed m z = 2 * embed m u` between same-syndrome shell points in the sum box forces `x = u` and `u = z`. Thus the deterministic syndrome and integer-conversion portions of the progression-free construction are checked; existence of a suitable random matrix and all weighted estimates remain separate.

`KiwiLean/S0282/Selection.lean` formalizes the fixed-matrix weighted cell-selection argument. `exists_large_cell_of_weighted_bad_bound` is an abstract finite averaging theorem: from the total-size identity, the Cauchy–Schwarz lower bound on squared cell sizes, and the same-cell bad-pair upper bound, it selects a cell of size at least `N/(2Q)` whose bad count is at most `8(η+Q/N)` times its squared size. The proof splits small and large cells, bounds the small-cell squared-size contribution by `N²/(2Q)`, and derives a strict contradiction if every large cell fails the bad-pair bound. `sum_cell_card` and `div_card_le_sum_cell_card_sq` supply the exact finite-fiber size identity and Cauchy–Schwarz hypothesis. `exists_large_syndrome_cell` specializes the result to `cell E f s` and `sameCellBad f B s`, so it applies directly once the random-matrix expectation/Markov bound is proved.

`KiwiLean/S0282/Random.lean` proves the exact random-matrix fiber count without introducing a probability measure. For prime `q` and nonzero `x`, evaluation `H ↦ syndrome H x` is a surjective additive homomorphism, constructed using a nonzero coordinate as a pivot. `card_syndrome_ker_mul` and `card_filter_syndrome_eq_zero_mul` therefore prove that the zero-syndrome fiber cardinality times `q^ℓ` is exactly `q^(ℓ*d)`, the total matrix count. `exists_syndrome_ne_zero_of_card_lt` applies a finite union bound: for every finite set `X` of nonzero vectors with `|X| < q^ℓ`, some matrix has nonzero syndrome on every member of `X`.

`KiwiLean/S0282/ShortVectors.lean` discharges the Hamming-ball counting hypothesis. `supportEntries` lists the sorted nonzero coordinate/value pairs; it is injective and has length `coordWeight`. Mapping into the explicit finite union of `List.ofFn` images of lengths at most `t` proves `card_codeLists_le` and then `card_shortVectors_zmod_le`: there are at most `(t+1)(d*q)^t` nonzero vectors of weight at most `t`. `exists_noShortKernel_of_bound_lt` converts the strict numerical inequality `(t+1)(d*q)^t < q^ℓ` into an actual `NoShortKernel H t`. Finally, `exists_noShortKernel` uses exponential unboundedness to obtain some `ℓ` for every prime `q`, positive `d`, and `t`; this fixed-parameter existence theorem does not claim the manuscript’s asymptotic growth control on `ℓ`.

`KiwiLean/S0282/Pairs.lean` completes the finite random-cell argument. `sum_sameCellBadTotal` double-counts same-cell bad ordered pairs over all matrices and syndromes. Off-diagonal pair fibers use the exact nonzero-difference count, while `card_diagonalPairs_le` bounds the diagonal contribution by `N`. The resulting estimate is `sum_H Z(H) ≤ T(ηN²/Q+N)` when `|B| ≤ ηN²`. A finite Markov/union selector combines this with the quantitative short-kernel failure bound. Finally, `exists_large_syndrome_cell_of_random` assembles everything: for `4(t+1)(dq)^t < q^ℓ`, it produces a `NoShortKernel` matrix and a cell of size at least `N/(2Q)` whose same-cell bad count is at most `8(η+Q/N)` times the squared cell size. These are explicit finite hypotheses and conclusions; no probability measure or unproved random premise is hidden.

`KiwiLean/S0282/Sphere.lean` constructs the finite input sphere. `boxVec` maps `Fin (2m+1)` digits to integers in `[-m,m]`; injectivity gives `card_box = (2m+1)^d`. `energy` is the sum of squared `natAbs` coordinates and is at most `dm²` on the box. Fiber decomposition and a strict sum contradiction prove `exists_large_sphere`: some `R < dm²+1` has `box.card ≤ (dm²+1) * |sphere m d R|`, with the real divided form in `exists_large_sphere_real`. The module also proves coordinate and `SumBox` bounds, `abs_sub_lt_of_mem_sphere` for the random theorem's `hbox`, `norm_sq_vec_eq_energy`, `constant_of_integer_sphere_threeAP`, and the characterization `x ∈ box m d ↔ ∀ j, |x j| ≤ m`.

`KiwiLean/S0282/Sign.lean` proves the local sign-symmetry estimate. Coordinate flip involutions show that every off-diagonal sign sum vanishes, while diagonal signs square to one. Expanding the squared inner product gives the exact identity `sum_{σ,τ} I(σ,τ)² = (2^d)(2^d) sum_j (x_j y_j)²`. Sign flips preserve the box, energy, and sphere. Since `w < |2I|` implies `w² ≤ 4I²`, `card_signBad_mul_w_sq_le` bounds the bad sign-pair count by the exact second moment, and `card_signBad_mul_w_sq_le_box` specializes it to `card(signBad) * w² ≤ 4 * (2^d) * (2^d) * d * m^4` on the box.

`KiwiLean/S0282/SignTransfer.lean` transfers the local estimate to the whole sphere without probability measures. `sourceMap` sends `(x,y,σ,τ)` to `(σx,τy)`. `card_sourceBad` sums the local bad counts over all base pairs, while `card_sourceBad_eq_sphereBad_mul_signPairs` proves that every target bad pair has exactly `4^d` source preimages by an explicit `card_bij` using involutivity. Cancelling this positive fiber factor in `card_sphereBad_le` proves `sphereBad.card ≤ N² * (4dm^4/w²)` for every `w > 0`.

`KiwiLean/S0282/Shell.lean` connects this to the literal norm shell. `energy_add_cast` proves `energy (x+y) = energy x + energy y + 2 * inner x y`, so on the radius-`R` sphere the shell deviation is exactly `2 * inner x y`. `shellBadPairs_eq_sphereBad` identifies the literal norm-shell bad set with `sphereBad`. `exists_large_shell_cell_of_random` then assembles the finite construction: given a nonempty sphere, `d > 0`, `w > 0`, `2m < q`, and `4(t+1)(dq)^t < q^ℓ`, it returns a `NoShortKernel` matrix and a cell of size at least `N/(2Q)` whose literal shell-bad count is at most `8(4dm^4/w²+Q/N)` times its squared size.

`KiwiLean/S0282/Sums.lean` defines `sumSet`, `shellSums`, and `embeddedShellSums`. It proves the sum-box, shell, and common-syndrome interfaces and identifies `badPair` with the literal `shellBadValue` on sphere pairs. `constant_of_shellSums_threeAP` proves that every vector three-term equation in the selected shell sums is constant, using the verified no-carry/syndrome bridge. `constant_of_embeddedShellSums_threeAP` transfers the same conclusion to the actual integer images under `embed m`.

`KiwiLean/S0282/Mass.lean` proves the weighted accounting exactly. `card_cellBadPairs_add_goodPairs` partitions all ordered cell pairs into bad and good pairs. `weightedGoodMass_eq_goodPairs` uses `sum_card_fiberwise_eq_card_filter` to show that the sum of representation counts over `shellSums` is exactly `goodPairs.card`. `sameCellBad_shellBadPairs` identifies the random theorem's bad set with `cellBadPairs`, and `weightedGoodMass_lower_of_bad_le` derives `(1-c)|A|² ≤ weightedGoodMass A R w` from a bad-count bound `|bad| ≤ c|A|²`.

`KiwiLean/S0282/Construction.lean` packages the finite result as `FiniteShellConstruction`. Besides the kernel, cell-size, bad-pair, and weighted-mass fields, it includes progression exclusion for vector shell sums, embedded shell sums, the cell itself, and `embeddedCell`. `constant_of_embeddedCell_threeAP` proves the optional integer-`A` clause by reflecting an embedded equation with `threeAP_of_embed_eq` and applying the exact integer-sphere theorem. `exists_finiteShellConstruction` assembles all fields from the preceding verified theorems.

`KiwiLean/S0282/Cardinality.lean` proves the actual integer cardinality interfaces. Injectivity on the sphere cell gives `(embeddedCell m A).card = A.card`. The pointwise integer sumset is exactly the image of `sumSet A`; since `sumSet A` lies in `box (2m) d`, its cardinality is at most `(4m+1)^d`. The sphere and cell estimates chain to `n ≥ (2m+1)^d/(2Q(dm²+1))`, with a positivity interface. `embeddedShellSums_subset_embeddedCell_add` proves the required `S ⊆ A+A`. The module also defines integer representation fibers and `integerWeightedMass`, with the general fiber-count identity.

`KiwiLean/S0282/IntegerMass.lean` transfers weighted mass to the actual integer sets. For a sphere cell, `embedded_sum_mem_embeddedShellSums_iff` identifies embedded good sums with vector good pairs. An explicit `Finset.card_bij` mapping `(x,y)` to `(embed m x, embed m y)` then proves `integerWeightedMass (embeddedCell m A) (embeddedShellSums m A R w) = weightedGoodMass A R w`. The general filter bound gives mass at most `n²`; combined with the construction's lower bound and exact embedded cardinality, `finiteShellConstruction_mass_bounds` proves `1-c ≤ mass/n² ≤ 1` for positive `n`.

`KiwiLean/S0282/Parameters.lean` gives an elementary explicit parameter family. For `D ≥ 200`, it chooses `d=D^10`, `m=D`, `w=D^8`, `t=2D^8`, `ℓ=32D^8`, and a prime `4D<q≤8D` using Bertrand. Natural-number power estimates prove the short-kernel inequality without logarithms. `exists_explicitShellConstruction` packages the resulting finite construction and large-sphere estimate. The key `explicit_box_lower` inequality is `2D^(D^10)Q(D^12+1) ≤ (2D+1)^(D^10)`.

`KiwiLean/S0282/Explicit.lean` derives the actual set-level estimates from that single box inequality. It defines the explicit integer `A`, `S`, `n`, `Q`, and sphere size; proves progression exclusion and `S ⊆ A+A`; and establishes `D^(D^10) ≤ n`, `|A+A| ≤ 5^(D^10)n`, and `Q/N ≤ 1/D`. The first bad-coefficient term simplifies to `4/D²`, so the total coefficient is at most `8(4/D²+1/D)`. `explicit_mass_lower_simple` and `explicit_mass_bounds` therefore bound normalized integer weighted mass between `1-8(4/D²+1/D)` and `1`.

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0282.sh
```

The script checks source hashes and cold-compiles all 22 modules—`Geometry`, `Embedding`, `Syndrome`, `Progressions`, `Selection`, `Random`, `ShortVectors`, `Pairs`, `Sphere`, `Sign`, `SignTransfer`, `Shell`, `Sums`, `Mass`, `Construction`, `Cardinality`, `IntegerMass`, `Parameters`, `Explicit`, `Sequence`, `Growth`, and `Closure`—from an empty local olean directory with warnings as errors and `--error=hasSorry`. The final replay passed with 179 axiom reports. Every report contains only `propext`, `Classical.choice`, and `Quot.sound`; the S0282 source scan found no `sorry`, `admit`, `native_decide`, or custom `axiom`.

## Outstanding ranked scope

None. The complete ranked statement and its claimed fixed-`ε`/`δ` scope are closed. The proof uses an explicit alternative parameter family and direct finite counting; no informal probability, asymptotic, or external computation premise is hidden.
