# Wave 41.4 scope: Stankova 213→123 confluence

Status: ✅ `KiwiLean.Wave41_4.wave41_4_ranked_closure` proves the complete ranked statement and passes the strict three-module cold replay with nine allowed-axiom reports.

## Ranked statement and Lean semantics

For every finite `n`, every `Young a` board on `Fin n → ℕ → Prop`, and every injective transversal `p` with `OnBoard a p`, the closure proves
```lean
∃! z, ReflTransGen (Move a) p z ∧ Terminal a z.
```
Thus every maximal sequence of actual 213→123 moves from every Young-diagram transversal ends at the same terminal transversal. This is the full arbitrary-order conjecture, not a fixed-board or fixed-choice statement.

The proof uses the local decrease measure, termination, and the Newman-style terminal-uniqueness induction already expressed in `Wave41_4.lean`. For local forks, disjoint witness triples are joined algebraically by commutation. A non-disjoint pair has union at most five columns, so the required kernel certificate is exactly the size-five local-fork check; this is sufficient for the manuscript's at-most-six-dots reduction and does not omit the disjoint six-dot case.

## Split kernel certificate

The former monolithic `boardCheck 5` reduction was replaced by independently checked rows:

- `perms5_eq` identifies the actual filtered permutation enumeration with an explicit list of 120 permutations.
- `monotone5_eq` identifies the actual monotone-floor enumeration with an explicit list of 126 floors.
- `row5_0` through `row5_125` prove each corresponding `rowCheckWith` result independently by `decide +kernel`.
- `check5` uses the two enumeration equalities and those 126 row theorems to prove `boardCheck 5 = true`.
- `boardCheck_sound` turns the Boolean result into the required join for arbitrary monotone floors, injective transversals, and pairs of legal moves.

The explicit-list equalities are themselves kernel-checked, so no row can be omitted or altered without detection. `replays/generate-wave41-4-split.py` documents the deterministic list/proof generation and leaves an already generated certificate unchanged. External Python enumeration is not a premise of the Lean theorem.

## Ranked boundary

This proves unique terminal forms for every finite Young diagram and transversal. It does not formalize the companion classification of all 30 length-three rewrite rules, the shape-Wilf inequality, or the injection between avoidance classes; those are separate statements.

## Verification

From `formalization/` run:

```bash
./replays/check-wave41-4-cold.sh
```

The replay checks all three source hashes and rebuilds every local module from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All nine reports use only `propext`, `Classical.choice`, and `Quot.sound`; nested Lean comments are removed before the script rejects `sorry`, `admit`, `native_decide`, and custom axioms. Every large finite row proof uses `decide +kernel`, never `native_decide`.
