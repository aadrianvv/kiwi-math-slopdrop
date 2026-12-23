# S0696 formalization scope

Status: 🟡 verified the normal-move unique-sum lemma for actual permutation vectors; the Gray cycle, skipped-move case, surface construction, and asymptotics remain open.

## Checked statements

`KiwiLean/S0696/UniqueSums.lean` defines `permVec σ j = (σ j).val + 1` for an actual `Equiv.Perm (Fin D)`, together with integer `normSq`, `dot`, and `NormalSwap`. A normal swap exchanges values `a` and `a+1` at two distinct coordinates and leaves every other coordinate unchanged.

The module proves:

- `permVec_normSq`: every permutation vector has the same squared norm, computed by reindexing with the permutation.
- `normSq_add_add_normSq_sub` and `dot_add_sub`: the exact parallelogram and orthogonality identities.
- `normalSwap_normSq_sub`: the difference of a normal swap has squared norm two.
- `coord_bounds_of_normSq_eq_two`: every coordinate of a vector of squared norm two lies in `[-1,1]`.

The main theorem `unique_sum_of_normalSwap` states that if `p,q,b,c` are actual permutation vectors, `b,c` form a normal swap, and `p+q = b+c`, then

```text
(p = b ∧ q = c) ∨ (p = c ∧ q = b).
```

The proof first uses equal permutation norms and the parallelogram identity to show `normSq (p-q) = 2`. Coordinatewise parity, inherited from `p+q = b+c`, forces the difference to vanish outside the two swap coordinates and to be odd at those coordinates. The coordinate bounds then give values in `{-1,0,1}`. Finally, `dot (p+q) (p-q) = 0` forces the two nonzero signs to oppose. Solving the sum and difference equations gives exactly the two indicated orders. No Gray ordering or surface object is assumed.

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0696.sh
```

The script builds the pinned dependencies, checks source hashes, compiles `UniqueSums.lean` from an empty local olean directory with `-DwarningAsError=true --error=hasSorry`, and prints eight axiom reports. Every report contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Outstanding ranked scope

The cyclic adjacent-value Gray ordering and deletion of its middle permutation, the skipped three-cycle unique-sum case, the tripartite graph and flag-surface link proofs, connected sums, all-order padding, every orientable/nonorientable genus, and all quantitative edge/vertex asymptotics remain unformalized. The checked normal-move lemma is one algebraic ingredient only; no full ranked closure is claimed.
