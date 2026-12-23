# R229: type-two pure `O`-sequences — scope

The ranked statement (Theorem 1 of the [manuscript](../results/enumerative-combinatorics/r229-pure-o-type-two/PROOF.md))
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
  the ratio comparison of Lemma 4 (4).

`KiwiLean/R229/Drops2.lean` — the induction step of Lemma 3's log-concavity:

- `D_cons_F` writes equation (1) as the interval sum `D_(cons a R) m = F (D R) (lo a R m) m`;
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

Replay: `bash replays/check-r229.sh` builds the seven modules.  Independently of Lean,
`python3 replays/check-r229-statements.py` re-checks the *statements* on 600 random boxes: equation (1),
`D_nonneg`, `D_pos_iff`, `D_lc`, `D_mono`, `F_mul_S1` and `F_mul_S2` hold numerically for the box model of
the manuscript's §2, so none of the formalized statements is vacuous or mis-stated., re-elaborates them with
`-DwarningAsError=true --error=hasSorry`, and checks that every reported theorem depends only on
`propext`, `Classical.choice` and `Quot.sound`.

## Not claimed

The unimodality theorem itself. The remaining obligations are exactly the manuscript's:

1. **Lemma 4, inequality (4)**: monotonicity of the ratio `D_C k / D_A k` for nested boxes, i.e.
   `D_C k · D_A ℓ ≥ D_C ℓ · D_A k` for `k < ℓ` and `C ≤ A`. The reduction is understood and the
   ingredients are checked: for a single-coordinate step `A = (R, a+1)`, `C = (R, a)` the ratio is
   `F(lo_A m, m) / F(lo_C m, m)` with `lo_C m = max (m-a) (n+a-m)` and `lo_A m = max (m-a-1) (n+a+1-m)`,
   so that `D_C m = D_A m - D_R (lo_A m)`. In the sliding regime `2m ≥ n+2a` the adjacent ratio
   inequality is equivalent to `D_R(l)F(m-a-1,m) ≥ D_R(m)F(l-a-1,l)`, which is exactly what `F_mul_desc`
   (after the change of variables of the window) delivers; in the expanding regime `2m ≤ n+2a` it is
   equivalent to the manuscript's `f(i-2)F(i,j) ≤ f(i-1)F(i-1,j+1)`, which follows from `F_mul_left_Icc`
   composed with `F_le`. What is missing is the case analysis at the transition `2m ∈ {n+2a, n+2a+1}`,
   the chain from adjacent indices to all `k < ℓ` (which uses `D_pos_iff` to avoid division by zero),
   and the iteration over the coordinates of `C ≤ A` via `D_mono`.
2. **The assembly of §4**: with `S = p_A + p_B` and `h = S - p_C`, that `h` is strictly increasing,
   then flat, then strictly decreasing, including the odd middle-degree case analysis. Not formalized.

Lemma 3 of the manuscript — nonnegativity, support and log-concavity of the truncated drops — and
inequality (3) of Lemma 4 are complete. Nothing here is weakened: the statements are the manuscript's.

No `sorry`, `admit` or added axiom appears in the checked files.
