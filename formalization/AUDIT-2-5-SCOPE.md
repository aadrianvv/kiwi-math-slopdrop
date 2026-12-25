# Audit 2.5 scope: simple Feigenbaum adjacency spectrum

Status: ✅ `KiwiLean.Feigenbaum.audit_2_5_ranked_closure` proves the complete ranked statement and passes the strict two-module cold replay with seven allowed-axiom reports.

## Ranked statement and Lean semantics

The closure packages all of the following for the actual recursive Feigenbaum adjacency matrices:

- `(adjacencyReal n).charpoly.roots.Nodup` for every `n ≥ 2`;
- the same simplicity conclusion at `n = 0`;
- `¬ (adjacencyReal 1).charpoly.roots.Nodup`, with the exact exceptional polynomial
  ```lean
  (adjacencyReal 1).charpoly = (X-C 2)*(X+1)^2;
  ```
- the edge characterization `Adj n i j` iff there are `k ≤ n` and `q` with the two endpoints equal to `q*2^k` and `(q+1)*2^k` in either order.

`adjacencyReal` is the real image of the integer zero-one matrix defined directly from `Adj`. Thus the root statement concerns the ranked graph spectrum, not an unrelated recurrence matrix. The Schur-complement recurrence, zero-pivot kernel argument, algebraic-conjugate transport, and backward gap invariant are local Lean proofs.

## Ranked boundary

This proves simplicity at every level `n ≥ 2` and identifies level one as the unique positive-level exception; level zero is also proved simple. It does not make a numerical floating-point or external polynomial-gcd certificate part of the proof.

## Verification

From `formalization/` run:

```bash
./replays/check-audit-2-5-cold.sh
```

The replay checks both source hashes and rebuilds every local module from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All seven reports use only `propext`, `Classical.choice`, and `Quot.sound`; nested Lean comments are removed before the script rejects `sorry`, `admit`, `native_decide`, and custom axioms.
