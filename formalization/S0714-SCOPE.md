# S0714 formalization scope

Status: ✅ full ranked closure. For every `d ≥ 2`, the explicit diamond-attached grid poset has cover-graph block dimension at most `d`, exact order dimension `d+2`, and exactly `4 * (4*d^2+7)^d` vertices. The construction uses the polynomial side length `4*d^2+7`; no Product Ramsey side length is assumed. No optimal-size or irreducibility claim is made.

## Final ranked theorem

`KiwiLean/S0714/Final.lean` proves `s0714_ranked_closure` with three components:

- `BlockDimensionLe (Elem (Grid d (gridN d))) d`;
- `IsDimension (· ≤ ·) (d+2)` on the same poset;
- `Fintype.card (Elem (Grid d (gridN d))) = 4 * (4*d^2+7)^d`.

`DimensionLe` means that some `k ≤ d` has a realizer with `k` ranked linear orders. `IsDimension` packages both the displayed upper realizer and minimality against every realizer size. `Elem.card` and `card_grid` give the exact vertex count.

## Upper realizer

`Basic.lean` defines the four-constructor `Elem W` poset, ranked linear orders, realizers, and dimension. `Grid.lean` proves that the coordinatewise grid has a `d`-order realizer and exactly `N^d` points. `Upper.lean` adds the two explicit reverse-block orders to the `d` coordinate orders, proving `hasRealizer_upper` with `d+2` orders.

## Lower bound

`Request.lean` and `Combinatorics.lean` develop conflicting reversal requests, request colors, padding, disjoint palettes, and monochromatic subset selection. `Threshold.lean` constructs the selected thresholds and the spare color `γ` for any proposed `d+1`-order realizer.

`Interior.lean`, `Conflicts.lean`, `Sign.lean`, and `Propagation.lean` formalize the interior requests and prove the plus/minus dichotomy and its endpoint propagation. `Entrance.lean` chooses a maximal valid diagonal shift, labels an entrance face, and proves that the resulting face map is injective separately on plus points and on non-plus points. Equal entrance faces and unequal maximal steps would contradict the proved sign-propagation theorems.

`Cardinality.lean` partitions the `m^d` interior points into those two subtypes. Each injects into a face type with `d^2*m^(d-1)` elements, where `m = 2*d^2+1`. Thus `m^d ≤ 2*d^2*m^(d-1)`, contradicting `m^d = m*m^(d-1) > 2*d^2*m^(d-1)`. Padding rules out every realizer with at most `d+1` orders, and `le_of_hasRealizer_pos` gives the general positive-dimensional lower bound.

## Cover-graph block dimension

`Cover.lean` uses mathlib's `SimpleGraph.hasse` and proves the exact neighbor sets of every `x`, `y`, and `z` vertex. In particular, comparisons from `x_a` to strictly larger base points are not covers because `base_a` is intermediate.

`Block.lean` defines `ConnectedOn` using restricted `ReflTransGen` paths. `BiconnectedOn` requires nonemptiness, connectedness, and connectedness or subsingleton status after every one-vertex deletion; `IsBlock` adds maximality. This is the standard no-articulation formulation, including singleton and bridge-block cases. Path induction proves that a path avoiding `base_w` cannot leave the diamond at `w`. Consequently every biconnected set is either base-contained or contained in one diamond.

`Dimension.lean` restricts the grid realizer to every base-contained subtype. `Diamond.lean` gives two explicit linear extensions of each diamond-contained subtype, with ranks `(x,base,y,z) = (0,1,2,3)` and `(x,y,base,z) = (0,1,2,3)`. Therefore base blocks need at most `d` orders and diamond blocks need at most `2 ≤ d` orders. `blockDimensionLe_grid` packages the complete block bound; it does not assume the cited external block upper-bound theorem.

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0714.sh
```

The script builds the pinned dependencies, checks all 17 source hashes, and recompiles every local module sequentially from an empty local olean directory with `-DwarningAsError=true --error=hasSorry`. It then checks all 184 entries in `checks/S0714Audit.lean`. The replay passed with exit zero; every report is empty or contains only `propext`, `Classical.choice`, and `Quot.sound`. There is no `sorry`, `admit`, custom axiom, or `native_decide` in the S0714 sources.

## Outstanding ranked scope

None. Optimal cardinality, irreducibility, and alternative constructions are outside the ranked statement and are not claimed.
