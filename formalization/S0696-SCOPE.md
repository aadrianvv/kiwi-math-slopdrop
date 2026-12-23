# S0696 formalization scope

Status: 🟡 verified unique-sum lemmas for actual permutation vectors in both move cases, their modular no-carry transfer, an explicit deleted-middle three-permutation witness, a complete cyclic Gray ordering of all permutation vectors, and the tagged tripartite simple-graph semantics; the actual middle deletion, surface links, and asymptotics remain open.

## Checked statements

`KiwiLean/S0696/UniqueSums.lean` defines `permVec σ j = (σ j).val + 1` for an actual `Equiv.Perm (Fin D)`, together with integer `normSq`, `dot`, `NormalSwap`, and `SkipCycle`. A normal swap exchanges values `a` and `a+1` at two distinct coordinates and leaves every other coordinate unchanged. A skipped cycle at distinct coordinates `r,u,t` has, for `0 < a`,

```text
b r = a,     c r = a + 1
b u = a + 2, c u = a
b t = a + 1, c t = a + 2
```

and agrees at every other coordinate.

The module proves:

- `permVec_normSq`: every permutation vector has the same squared norm, computed by reindexing with the permutation.
- `normSq_add_add_normSq_sub` and `dot_add_sub`: the exact parallelogram and orthogonality identities.
- `normalSwap_normSq_sub` and `skipCycle_normSq_sub`: the two differences have squared norms two and six respectively.
- `coord_bounds_of_normSq_eq_two` and `coord_bounds_of_normSq_eq_six`: the corresponding coordinate bounds `[-1,1]` and `[-2,2]`.
- `permVec_injective`: the permutation-vector representation is injective.

The main theorems `unique_sum_of_normalSwap` and `unique_sum_of_skipCycle` state that if `p,q,b,c` are actual permutation vectors, `b,c` form either specified move, and `p+q = b+c`, then

```text
(p = b ∧ q = c) ∨ (p = c ∧ q = b).
```

For a normal swap, equal permutation norms and the parallelogram identity give `normSq (p-q) = 2`. Coordinatewise parity confines the difference to the swap coordinates, and `dot (p+q) (p-q) = 0` forces opposite signs. For a skipped cycle, the squared norm is six. Parity gives values `±1` at `r,t` and even values in `{-2,0,2}` elsewhere. The remaining squared mass isolates exactly one coordinate `k` with difference `±2`. Orthogonality and injectivity of `permVec` force `k = u` and leave only the two sign patterns `d = b-c` and `d = -(b-c)`. Solving the sum and difference equations gives exactly the two indicated orders. No Gray ordering or surface object is assumed.

### Modular no-carry and tripartite semantics

`KiwiLean/S0696/Modular.lean` defines `modVec` and `permVecMod`. Since every coordinate of a sum of two permutation vectors lies in `[2,2D]`, two such sums have coordinate difference strictly bounded by `2D+1`. `permVecMod_add_eq_iff` therefore proves that equality modulo `2D+1` is equivalent to literal integer equality. `unique_sum_mod_of_normalSwap` and `unique_sum_mod_of_skipCycle` transfer both unique-sum conclusions to modular sums and to equality of the underlying permutations.

The module also defines `coordSum`, `permSum`, and proves `coordSum_permVecMod` by permutation reindexing. Its `Vertex` structure has a separate `A`, `B`, or `D` tag, a coordinate vector, and the corresponding exact sum constraint `0`, `permSum`, or `2 * permSum`. `tripartiteAdj` implements the three oriented edge formulas from manuscript §3 in both directions, with distinct tags keeping the classes separate even when their coordinates coincide. `tripartiteGraph` packages this relation as a `SimpleGraph` and proves symmetry and irreflexivity. This is the vertex/edge semantics only; no Gray set `B`, cycle set `C`, triangle classification, or link statement is assumed.

### Explicit deleted-middle witness

`KiwiLean/S0696/Cycle.lean` proves `exists_normal_pair_skipCycle`. For every natural `a > 0` with `a+2 ≤ D`, it chooses coordinates of values `a,a+1,a+2`, the identity as `middle`, and the two coordinate transpositions as `left` and `right`. It proves `NormalSwap (permVec middle) (permVec left)` and `NormalSwap (permVec middle) (permVec right)`, with adjacent-value parameters `a` and `a+1`, and proves `SkipCycle (permVec right) (permVec left)`. Deleting the middle therefore leaves precisely the skipped endpoint move analyzed above. The lemmas `ne_of_normalSwap` and `ne_of_skipCycle` prove that both move types have distinct endpoints. This constructs the local three-permutation pattern only; it does not by itself delete the middle of the full ordering.

### Complete cyclic Gray ordering

`KiwiLean/S0696/Gray.lean` defines an explicit adjacent-position relation `AdjSwap`, recursive insertion blocks, alternating block orientations, and the resulting `gray` list. The development proves every consecutive insertion is an adjacent swap, handles alternating block boundaries, and proves the closing seam by two-step induction on the even number of blocks. For every input list `l`, `gray_perm_permutations'` proves that `gray l` is permutation-equivalent to mathlib’s complete permutation list. Consequently `mem_gray_iff`, `nodup_gray`, and `length_gray` give exact membership, nonduplication when `l` is nodup, and length `l.length!`. `adjChain_gray` proves every consecutive pair is an `AdjSwap`, and `cyclicAdjSwap_gray` proves the same for the closing pair whenever `l.length ≥ 2`.

`KiwiLean/S0696/Inverse.lean` turns a nodup list `l` containing every `Fin D` into an actual `Equiv.Perm (Fin D)` using `List.Nodup.getEquivOfForallMemList`. Its inverse permutation vector satisfies the definitional formula `listVector_apply`: the entry at `x` is `l.idxOf x + 1`. The index lemmas for adjacent list swaps prove `normalSwap_listVector`: every adjacent-position swap becomes a `NormalSwap` of inverse permutation vectors, with the two vector entries given by consecutive positions and every other coordinate unchanged. `listVector_injective` proves that this representation loses no list information.

The total map `vectorOfList` packages the proofs for members of `gray (List.finRange D)`, and `grayVectors D` maps the complete Gray list to actual permutation vectors. The final theorems are:

- `adjChain_grayVectors D`: every consecutive pair is a `NormalSwap`;
- `nodup_grayVectors D`: all vectors are distinct;
- `length_grayVectors D`: there are exactly `D!` vectors;
- `cyclicNormalSwap_grayVectors D`: for `D ≥ 2`, the closing pair is also a `NormalSwap`.

Thus the full cyclic adjacent-value Gray ordering required by manuscript §2 is verified. The separate operation of deleting its second entry and the resulting mixed normal/skipped cycle are not yet packaged.

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0696.sh
```

The script builds the pinned dependencies, checks source hashes, compiles `UniqueSums.lean`, `Modular.lean`, `Cycle.lean`, `Gray.lean`, and `Inverse.lean` from an empty local olean directory with `-DwarningAsError=true --error=hasSorry`, and prints forty axiom reports. Every report contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Outstanding ranked scope

Deleting the second entry of the verified Gray ordering and packaging the resulting mixed normal/skipped cycle, the actual tripartite graph and flag-surface link proofs, connected sums, all-order padding, every orientable/nonorientable genus, and all quantitative edge/vertex asymptotics remain unformalized. The checked ingredients are substantial but do not amount to a full ranked closure.
