# R229: type-two pure `O`-sequences — scope

The ranked statement (Theorem 1 of the [manuscript](../results/algebra-and-coding/r229-pure-o-type-two/PROOF.md))
is that **every pure `O`-sequence of type two is unimodal**, in arbitrary codimension and socle degree:
it increases strictly up to its interval of maxima and decreases strictly thereafter. Two maximal
monomials of common degree `e` give the rank numbers

    h k = # { v : v ≤ A or v ≤ B,  |v| = k } = rank A k + rank B k - rank (A ⊓ B) k,

where `rank V k` counts the exponent vectors below `V` of total degree `k`.

## What is checked

`KiwiLean/R229/Basic.lean` — the box model:

- `box V` is the exponent box `{v : ∀ i, v i ≤ V i}`, with `mem_box` and `card_box : |box V| = ∏ i, (V i + 1)`;
- `deg V` is the total degree, `rank V k` the number of box points of total degree `k`;
- `rank_eq_zero_of_lt`, and the complement symmetry `rank_compl : rank V k = rank V (deg V - k)` for
  `k ≤ deg V`, from the involution `compl`.

`KiwiLean/R229/Drops.lean` — the truncated drops of §2:

- the integer rank numbers `p V k` with `p_cons` (the chain convolution `p_(R,a) k = ∑ j ∈ [0,a], p_R (k-j)`),
  `p_eq_rank`, `p_zero_of_neg`, `p_zero_of_deg_lt`, the total degree `nint V` and the symmetry
  **`p_symm : p V k = p V (nint V - k)`**;
- the right drop `rdrop V k = p V k - p V (k+1)`, its descent `rdrop_cons` and the telescoping
  `isum_rdrop`, plus `telescope` and `rdrop_cons_eq : rdrop (cons a R) k = p R (k-a) - p R (k+1)`;
- the truncated drops `D V k` (`rdrop` on `2k ≥ nint V`, zero below) and **equation (1) of the
  manuscript in both forms**: `D_cons` as the range sum and `D_cons_Icc` as
  `D_(R,a) k = ∑ s ∈ [max (k-a) (n_R+a-k), k], D_R s`, with the helpers `lo`, `lo_le`,
  `lo_ge_half`, `p_lo` and the interval-to-range bridge `Icc_eq_image_range`, `sum_Icc_range`;
- **Lemma 3, nonnegativity**: `D_nonneg : 0 ≤ D V k` in every dimension, by induction on the number
  of coordinates from the unit mass `p_zero_dim`.

`KiwiLean/R229/Nested.lean` — the nested-box comparison of §3:

- the one-coordinate step **`D_step : D_(R,a) k ≤ D_(R,a+1) (k+1)`** (the sums in (1) start at the same
  place and the second extends one term), its iteration `D_step_iter`, and the common-head comparison
  `D_cons_le_cons`, whose engine is the segment-sum monotonicity `sum_range_le`
  (`∑ t < k-c+1, f (c+t) ≤ ∑ t < k'-L+1, f (L+t)` for `L ≤ c ≤ k ≤ k'` and `f ≥ 0`);
- **Lemma 4, inequality (3)**: `D_mono : D C k ≤ D A (k + (nint A - nint C))` whenever `C ≤ A`
  coordinatewise, by induction on the number of coordinates.

`KiwiLean/R229/LogConcave.lean` — the beginning of Lemma 3's log-concavity:

- the segment sums `F f i j` over `[i, j]` and the shifted sums `G f i n` over `n` consecutive integers,
  with the bridge `F_eq_G`, the decompositions `F_succ_top`, `F_pred_bot`, and monotonicity in the segment
  (`F_le`);
- the endpoint decompositions without arithmetic in the endpoints (`F_bot_gen`, `F_top_gen`) and the
  relative ones (`F_bot`, `F_succ_top`, `F_pred_bot`);
- the two summed log-concavity bounds, both by induction: **`F_mul_left_Icc`**
  (`f (i-1) F f (i+1) (j+1) ≤ f i F f i j`) and **`F_mul_right_Icc`**
  (`f (j+1) F f i j ≤ f j F f (i+1) (j+1)`), together with the shifted right-endpoint form
  `F_mul_right_shift` and `F_mul_left_shift`;
- **the two interval-sum comparisons of Lemma 3**, `F_mul_S1`
  (`F(i+1,j-1) F(i-1,j+1) ≤ F(i,j)²`) and `F_mul_S2` (`F(i-1,j-1) F(i+1,j+1) ≤ F(i,j)²`), derived
  exactly as in the manuscript from the endpoint decompositions and the summed bounds;
- `F_mul_desc`, the descending summed bound `f(i-1) F(i,j) ≤ f(i) F(i-1,j-1)`, which is the input for
  the ratio comparison of Lemma 4 (4);
- **`F_mul_shift` and `F_mul_shift_Icc`**, the sliding bound of Lemma 4: `f i F(i+1,j+1) ≤ f(i+1) F(i,j)`,
  which is what the manuscript's case `2k ≥ n+2a+2` needs, and **`F_mul_left2`**, the expanding bound
  `f(i-1) F(i+1,j) ≤ f i F(i,j+1)`, which is the input for the case `2k ≤ n+2a`.

`KiwiLean/R229/Drops2.lean` — the induction step of Lemma 3's log-concavity:

- `D_cons_F` writes equation (1) as the interval sum `D_(cons a R) m = F (D R) (lo a R m) m`;
- the two regime forms of equation (1): `D_cons_lo_sliding(_succ)` (the window `[m-a, m]`, respectively
  `[m-a-1, m]`) and `D_cons_lo_expanding(_succ)` (the window `[n_R+a-m, m]`, respectively
  `[n_R+a+1-m, m]`);
- **the ratio comparison of Lemma 4 (4) for a single-coordinate pair across adjacent degrees, complete**:
  `D_ratio_sliding` (`2k ≥ n_R+2a+2`, from `F_mul_shift_Icc`), `D_ratio_expanding`
  (`2(k+1) ≤ n_R+2a`, from `F_mul_left2`), the three transition values `D_ratio_transition_lo`
  (`2k = n_R+2a-1`), `D_ratio_transition_mid` (`2k = n_R+2a`) and `D_ratio_transition_hi`
  (`2k = n_R+2a+1`, where the two windows of `D_A` agree), and their combination `D_ratio_cons`,
  which covers every degree `k`; and **`D_ratio_pair`**, the complete inequality (4) for the
  single-coordinate pair `C = cons a R ≤ A = cons (a+1) R` and all degrees `k ≤ ℓ`, by induction on the
  degree difference: the positive case multiplies the adjacent inequality with the induction hypothesis
  and cancels, and the two vanishing cases use `D_pos_iff` (the support of `D_A` is the interval
  `[max ⌈n_A/2⌉ M_A, n_A]`, and `n_C ≤ n_A` forces `D_C ℓ = 0` when `ℓ > n_A`);
- **`D_adjacent_cons`**: if the drops of `R` are nonnegative and log-concave, then the adjacent drops of
  `cons a R` satisfy `D(k-1) D(k+1) ≤ D(k)²` for every `k`. Below the support both sides vanish; in the
  sliding regime `2k ≥ n_R + 2a` the neighbouring sums are bounded by `F(k-a-1, k-1)` and
  `F(k-a+1, k+1)` and `F_mul_S2` applies; in the expanding regime `2k ≤ n_R + 2a` they are bounded by
  `F(i+1,j-1)` and `F(i-1,j+1)` with `i = n_R+a-k`, `j = k`, and `F_mul_S1` applies.

`KiwiLean/R229/Support.lean` and `KiwiLean/R229/Lemma3.lean` — **Lemma 3, complete**:

- `F_pos`: a nonnegative sequence has a positive interval sum exactly when one of its terms is positive;
- **`D_pos_iff`**: `D_V k > 0` exactly when `2k ≥ n_V`, `k ≤ n_V` and `k` dominates every coordinate of
  `V` (the unrolled form of `D_V k > 0 ↔ max{⌈n_V/2⌉, M_V} ≤ k ≤ n_V`), by induction on the number of
  coordinates on the interval sum of (1), with `coord_le_nint`;
- `lc_of_adjacent`: a nonnegative adjacent-log-concave sequence whose positivity set is an interval is
  log-concave, by a cross-multiplied induction that cancels the positive middle term;
- **`D_lc`**: the truncated drops satisfy `D_V (x-1) D_V y ≤ D_V x D_V (y-1)` for `x ≤ y`, in every
  dimension, combining `D_adjacent_cons` with `D_pos_iff` and `lc_of_adjacent`.

`KiwiLean/R229/Assembly.lean` — the inputs of the §4 assembly:

- `box_inter`: `box A ∩ box B = box (A ⊓ B)` for the coordinatewise minimum, hence the degree-`k`
  slices intersect in the degree-`k` slice of the box of the minimum;
- **`hrank_eq`, equation (5) of the manuscript for `r = 2`**: the rank numbers of the union of the
  two boxes satisfy `h_k = rank A k + rank B k - rank (A ⊓ B) k`, by inclusion–exclusion;
- `p_gain_upper` and `p_gain_lower`, the two halves of the successive differences of the rank numbers:
  `p_V k - p_V (k+1) = D_V k` above the middle degree and `p_V (k+1) - p_V k = D_V (n_V - k - 1)` below it;
- the §4 shape of the sum `S k = p_A k + p_B k` of two rank-number sequences of a common degree `e`,
  in unrolled form: `S_step_lower` and `S_step_upper` (the steps of `S` are the summed drops
  `D_A + D_B` at the reflected, respectively the original, degree), `D_add_pos` (a sum of two drops is
  positive iff one of them is), `D_lower_pos_iff` and `D_upper_pos_iff` (which read the support of a drop
  off the box), and the resulting **`S_strict_lower`, `S_strict_upper`, `S_flat_upper`**: `S` gains
  strictly below the middle degree exactly when one maximal monomial is dominated by the reflected
  degree, and above the middle degree it drops strictly, respectively is constant, exactly when one,
  respectively neither, of the maximal monomials is dominated by the degree.  This is the manuscript's
  "`S` increases strictly for `0 ≤ k < T`, stays constant for `T ≤ k < b` and decreases strictly for
  `b ≤ k < e`", with `T = e - b` and `b` the smallest degree dominating a maximal monomial.

`KiwiLean/R229/Chain.lean` — **Lemma 4, inequality (4), complete for arbitrary nested boxes**:

- `boxDiff` measures the total coordinate difference, and `boxDiff_update_lt` proves that increasing one deficient coordinate strictly decreases it.
- `D_pos_of_nested_of_product_pos` proves that if `C ≤ B ≤ A`, `k ≤ ℓ`, and `D_C ℓ · D_A k > 0`, then both intermediate drops `D_B k` and `D_B ℓ` are positive. The proof reads all three support intervals from `D_pos_iff` and uses `nint_mono`.
- `D_ratio_chain` composes two adjacent ratio inequalities and cancels the positive intermediate drop without division.
- `D_ratio_nested_aux` inducts on the remaining coordinate difference, applying `D_ratio_step` at one coordinate and the induction hypothesis to the updated box. The zero-product case is trivial by nonnegativity.
- **`D_ratio_nested`** concludes `D_C ℓ · D_A k ≤ D_C k · D_A ℓ` for every `C ≤ A` coordinatewise and every `k ≤ ℓ`. Thus Lemma 4(4) is now complete, not merely available for one-coordinate steps.

`KiwiLean/R229/Sign.lean` — the lower and upper sign steps for the actual two-box sequence:

- `cap`, `hseq`, `dropSum`, and `upperResidual` define the coordinatewise minimum, the integer rank sequence `p_A + p_B - p_(A⊓B)`, the summed upper drops, and their residual after subtracting the minimum-box drop.
- `p_step_le_of_not_lower` rules out a rank gain outside the lower half, including the odd central step by symmetry.
- **`hseq_strict_lower`** proves the manuscript's lower-range argument: if the summed rank numbers gain strictly, then the union rank sequence gains strictly. When the minimum box also gains, `D_mono` bounds its gain by each summand's gain at the shifted reflected degree.
- **`hseq_upper_step`** identifies the upper successive difference of `hseq` exactly with `upperResidual`.
- **`D_ratio_dropSum`** adds the two instances of `D_ratio_nested`; **`upperResidual_nonneg_of_nonneg`** and **`upperResidual_pos_of_pos`** cancel a positive summed drop to propagate nonnegativity and strict positivity of the residual to every later degree.

`KiwiLean/R229/Central.lean` — explicit support thresholds and shared range interfaces:

- `maxCoord`, `halfCeil`, `supportStart`, and `threshold` define the largest coordinate, the ceiling of half the total degree, the support start `B_V`, and `b = min B_A B_B`.
- **`D_pos_start`** and **`dropSum_pos_iff`** identify positivity exactly with `B_V ≤ k ≤ n_V` and `b ≤ k ≤ e`.
- **`Sseq_strict_lower_of_lt_threshold`**, **`Sseq_strict_upper_of_threshold_le`**, and **`Sseq_flat_of_middle`** prove the summed sequence's strict/flat ranges; **`hseq_strict_lower_of_lt_threshold`** completes the union's entire lower range.
- Single-box middle flatness, rank monotonicity, and threshold-range residual propagation are packaged for the central cases and final upper tail.

`KiwiLean/R229/Odd.lean` — the odd middle-degree case. If one largest coordinate is below `b` and the central interval is nonempty, `odd_central_data` proves `e = 2T+1`, `b = T+1`, and `B_C ≤ T`. The central union step is strict when `T ≤ c`, flat when `c < T`, and a flat central step is followed by strict decrease.

`KiwiLean/R229/Same.lean` — the shared-largest-coordinate case, in head-coordinate form. The common minimum has the same support threshold as the two generators, so all central steps are flat. At the threshold, a generator whose head equals `b` has drop at least the common minimum's drop; hence the upper residual is nonnegative at `b` and at every later degree.

`KiwiLean/R229/Different.lean` — the distinct-largest-coordinate case. Sums over all coordinates except the distinguished head prove `M_C ≤ T`, `c ≤ 2T`, and `B_C ≤ T`. Throughout the central interval the union step equals `D_C k`: it is strict for `k ≤ c` and flat for `c < k`. If a flat central step occurs, the upper residual is positive from `b` onward, giving strict decrease throughout the upper tail.

`KiwiLean/R229/Unimodal.lean` — propagation and finite-sequence assembly:

- `TailLaws` requires both nonincreasing steps and strictly decreasing steps to propagate through the tail. The second law is essential: nonincreasing propagation alone would allow flat steps after the last maximum.
- **`exists_unimodal_plateau`** constructs the first and last maxima with `Finset.min'` and `Finset.max'`, proving strict increase before the first maximum, equality throughout the maximal plateau, and strict decrease after the last maximum.
- **`max_plateau_of_strict_shape`** additionally proves that every entry is bounded by the plateau value and every plateau entry equals it.
- The odd, shared-head, distinct-head, and empty-central-gap cases are each instantiated as `TailLaws`, using the nonincreasing and strict tail theorems proved in the preceding modules.

`KiwiLean/R229/Closure.lean` — **the complete positive type-two theorem**:

- Coordinate permutations preserve `deg`, `maxCoord`, `supportStart`, `cap`, `threshold`, `hseq`, and `upperResidual`; `Equiv.swap 0 i` transfers the shared-head proof to an arbitrary largest coordinate. Commutation lemmas handle either ordering of the two generators.
- Largest coordinates are attained and are unique in the nonempty central case. The global split covers the empty central gap, odd middle degree, shared largest coordinate, and distinct largest coordinates; the empty-dimensional case contradicts the distinct-generator hypothesis.
- **`exists_hseq_plateau`** proves the strict plateau shape for the integer inclusion–exclusion sequence in arbitrary codimension and socle degree.
- **`hseq_eq_hrank`** identifies that integer sequence with the actual natural-number `hrank` of the union of the two boxes, including the cast through inclusion–exclusion subtraction.
- **`ranked_type_two_unimodal`** is the full positive ranked statement: for equal-degree `A,B` with `deg (A ⊓ B) < deg A`, there are `m ≤ n ≤ deg A` such that every rank is at most `hrank A B m`, every entry between `m` and `n` equals that maximum, steps before `m` are strictly increasing, steps inside the plateau are flat, and steps after `n` are strictly decreasing.

`KiwiLean/R229/Composition.lean` — finite composition and exact rank formulas:

- **`card_antidiagonalTuple`** proves stars and bars by an explicit equivalence between fixed-cardinality multisets and exponent vectors, using `Sym.card_sym_eq_choose`; no large finite enumeration is used.
- `rank_const_eq_filter` and **`rank_one_eq_choose`** connect constant boxes to filtered antidiagonal tuples and binary boxes to `powersetCard`.
- For `c < t < 2(c+1)`, `rank_const_add_violations` partitions tuples into the bounded set and disjoint single-coordinate violation sets. Subtracting `c+1` from a violating coordinate gives the shifted-tuple cardinality exactly.
- **`drop_const_five`** derives the five-chain drop `rank(t)-rank(t-1) = choose(t+3,3) - 5*choose(t-c+2,3)` from two consecutive bounded-rank formulas and binomial recurrences.
- Flat-middle rank lemmas compute `rank (cons a R) k = |box R|` when `deg R ≤ k ≤ a`. Their consequences compute the second generator's rank and prove the constant intersection drop without expanding any large box. Zero-suffix and zero-head rank reductions are also verified.

`KiwiLean/R229/Sharp.lean` — **explicit type-three sharpness and the combined closure**:

- The formalized witness uses 25 variables and common degree 1240:
  `A = x^804 y^413 Z`, `B = x^413 y^804 Z`, and `E = (z1...z5)^248`, where `Z = z1...z23`.
  Their pairwise intersection `C = x^413 y^413 Z` has degree 849; every intersection with `E` has degree five and therefore vanishes in the degrees used below.
- On `436 ≤ k ≤ 804`, both `A` and `B` have rank `414 * 2^23`. On `436 ≤ k ≤ 826`, the rank drop of `C` is exactly `2^23 = 8,388,608`.
- `hrank3` is the actual rank of the union of the three boxes. An addition-only three-set inclusion–exclusion theorem avoids truncated natural subtraction. On the flat range, **`rankDrop3_sharp_eq_sub`** proves `Δh3(k) = ΔhE(k) - 2^23`.
- The five-chain formula gives `ΔhE(802) = 8,390,860` and `ΔhE(803) = 8,385,005`. Consequently **`rankDrop3_sharp_802 = 2252`** and **`rankDrop3_sharp_803 = -3603`**, so `h803 < h802` and `h803 < h804`.
- **`ranked_type_three_nonunimodal`** records the common degrees, pairwise incomparability, and both strict inequalities. **`r229_ranked_closure`** conjoins this witness with the arbitrary-codimension positive type-two theorem, discharging the complete ranked row.

Replay: `bash replays/check-r229.sh` checks source hashes and builds all nineteen modules sequentially from an empty local olean directory with `-DwarningAsError=true --error=hasSorry`. All 137 axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. Independently of Lean, `python3 replays/check-r229-statements.py` re-checks the statements on 600 random boxes and evaluates the exact type-three drops, including `8,390,860 - 2^23 = 2252` and `8,385,005 - 2^23 = -3603`. The strict replay passed all nineteen modules, all 137 reports, and every numerical cross-check.

## Closure status

✅ **R229 is fully closed.** Both ranked obligations are proved with their original quantifiers and scope: arbitrary type-two pure `O`-sequences are unimodal with flat steps only at the maximum, and the explicit type-three example proves the universal type threshold sharp. No hypothesis is weakened and no part of the statement is assumed.

No `sorry`, `admit`, `native_decide`, or added axiom appears in the checked files.
