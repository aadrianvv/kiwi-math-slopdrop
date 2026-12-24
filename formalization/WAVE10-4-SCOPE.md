# Wave 10.4 scope: dense permanent one-edit counterexample

Status: ✅ `KiwiLean.Wave10_4.wave10_4_ranked_closure` proves the complete ranked statement and passes the strict two-module cold replay with 4 allowed-axiom reports.

## Ranked statement and Lean semantics

The ranked row asks for a balanced bipartite graph with minimum degree `n−3`, biadjacency matrix invertible modulo three, and no single-entry edit making the permanent nonzero modulo three.

`witness m` is a square binary matrix indexed by `Vertex m = Fin m × Fin 3`, so its row and column sides have the same cardinality `3m`; this is the actual balanced biadjacency representation. `rowDegree` and its transpose count entries equal to one on the two sides. Matrix `det` and `permanent` are mathlib's actual determinant and sum-over-permutations permanent over `ZMod 3`.

The closure packages all ranked components:

- for every `m ≥ 6` with `3 ∣ m`, the matrix has order `3m`, binary entries, row and column degrees at least `3m−3`, nonzero determinant, zero permanent, and zero permanent after replacing any one entry by any residue;
- `degree_at_last` proves the exact value `3m−3` on the last row of every diagonal block and the corresponding column, so the degree bound is attained rather than merely estimated; and
- for every `0 < ε < 1/2` and every `N`, some example has order above `N` and both side degrees strictly above `(1/2+ε) * 3m`, with the same determinant and all-edit permanent conclusions.

Allowing an arbitrary residue for the edited entry includes both binary flips. The separate multi-entry `t`-edit extension is outside the ranked row and is not claimed.

## Verification

From `formalization/` run:

```bash
./replays/check-wave10-4.sh
```

The replay checks source hashes and rebuilds `Wave10_4.lean` and `Wave10_4Closure.lean` from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All four reports use only `propext`, `Classical.choice`, and `Quot.sound`; `sorry`, `admit`, `native_decide`, and custom axioms are rejected. The quotient-polynomial and block arguments are local Lean proofs, and the optional Python sanity check is not a premise. No ranked obligation remains.
