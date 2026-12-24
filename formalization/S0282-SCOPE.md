# S0282 formalization scope

Status: 🟡 verified progression geometry, deterministic syndrome obstruction, no-carry transfer, exact random-syndrome fibers, the combined finite random-cell theorem, the large lattice-sphere construction, local/global sign bounds, the literal finite random shell-cell theorem, progression-free shell sums, and the exact weighted-mass identity/lower bound; final finite packaging, asymptotic parameters, and the final limit remain open.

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

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0282.sh
```

The script checks source hashes, compiles `Geometry.lean`, `Embedding.lean`, `Syndrome.lean`, `Progressions.lean`, `Selection.lean`, `Random.lean`, `ShortVectors.lean`, `Pairs.lean`, `Sphere.lean`, `Sign.lean`, `SignTransfer.lean`, `Shell.lean`, `Sums.lean`, and `Mass.lean` from an empty local olean directory with warnings as errors and `--error=hasSorry`, and prints 107 axiom reports. Every report contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Outstanding ranked scope

Final packaging of the finite construction, asymptotic choice of parameters, thin-sumset asymptotics, and the final weighted pair-mass limit are not formalized. The large sphere, literal shell bad-pair bound, finite random-cell theorem, progression-free shell sums, and exact weighted-mass identity/lower bound are verified; the checked lemmas do not themselves establish the required final cardinalities, asymptotics, or any fixed-`ε`/`δ` counterexample. No full ranked closure is claimed.
