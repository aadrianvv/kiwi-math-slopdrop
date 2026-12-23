# S0696 formalization scope

Status: 🟡 verified unique-sum lemmas for actual permutation vectors in both the normal-move and skipped-three-cycle cases; the Gray cycle, surface construction, and asymptotics remain open.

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

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0696.sh
```

The script builds the pinned dependencies, checks source hashes, compiles `UniqueSums.lean` from an empty local olean directory with `-DwarningAsError=true --error=hasSorry`, and prints fourteen axiom reports. Every report contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Outstanding ranked scope

The cyclic adjacent-value Gray ordering and deletion of its middle permutation, the tripartite graph and flag-surface link proofs, connected sums, all-order padding, every orientable/nonorientable genus, and all quantitative edge/vertex asymptotics remain unformalized. The checked unique-sum lemmas are algebraic ingredients only; no full ranked closure is claimed.
