# P2a scope: Speyer’s quadratic coefficient

Status: ✅ `KiwiLean.Speyer.Structure.speyer_p2a_quadratic` proves the complete ranked statement and passes the strict 191-module cold replay with 285 allowed-axiom reports.

## Ranked statement and Lean semantics

For every finite ground type `E`, the packaged theorem proves both ranked obligations:

1. For **every** `M : Matroid E`, including empty matroids and matroids with loops or coloops,
   ```lean
   0 ≤ (actualG M).coeff 2.
   ```
2. For all `N M : Matroid E`, if `N ≤m M`, both are `CircuitConnected`, and `2 ≤ N.E.ncard`, then
   ```lean
   (actualG N).coeff 2 ≤ (actualG M).coeff 2.
   ```
   Thus both matroids are connected and the minor has at least two elements; the ambient ground set is correspondingly at least as large. This is the ranked connected-minor monotonicity statement, not merely a one-step deletion/contraction inequality.

`actualG` is the actual real-polynomial normalization of the Fink–Speyer basis-cone Laurent formula used by the ranked entry. It assigns `1` to the empty matroid and `0` to a nonempty matroid with a loop or coloop. On the remaining matroids it uses the normalized component/`H`-polynomial construction. The development proves independence of the chosen ground chart and character system, the actual diagonal coefficient formula, series/parallel and component reduction, the rebuilt mixed-positivity pair, and the connected-minor chain. The final theorem supplies every one of these arguments locally; no `FSSPositivePair`, positivity, displacement, published-interface, or finite-certificate hypothesis remains as a premise.

The separate `speyer_p2a_quadratic_deletion_contraction` theorem also records the superadditive one-step inequality when deletion and contraction remain connected, but the ranked closure does not depend on treating that auxiliary statement as a substitute for arbitrary connected-minor monotonicity.

## Ranked boundary

This covers quadratic nonnegativity in arbitrary rank and corank and the stated connected-minor monotonicity. It does not claim coefficientwise positivity, the quartic or higher coefficients, or a formalization of equivariant K-theory and its published equivalence to the basis-cone formula. The ranked entry expressly uses the basis-cone formula, which is the definition formalized here.

## Verification

From `formalization/` run:

```bash
./replays/check-speyer-p2a-cold.sh
```

The replay checks all 191 source hashes and rebuilds the complete local import closure from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. It requires the final theorem’s axiom report. All 285 reports use only `propext`, `Classical.choice`, and `Quot.sound`; nested Lean comments are removed before the script rejects `sorry`, `admit`, `native_decide`, and custom axioms throughout the closure.
