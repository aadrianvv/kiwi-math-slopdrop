# Wave 4.3 scope: unrestricted inducibility of Q4

Status: ✅ `KiwiLean.Wave4_3.Bridge.wave4_3_ranked_closure` proves the complete ranked statement and passes the strict three-module cold replay with 25 allowed-axiom reports and an axiom-free topological-witness theorem.

## Ranked statement and Lean semantics

The ranked row is `J(Q₄) = 1/2` for unrestricted topological-tree hosts. `Host.Topological` is defined recursively in `Wave4_3Closure.lean`: a leaf is topological, and a node is topological exactly when its outdegree is not one and every child is topological. Thus the final theorem quantifies over precisely finite rooted trees with no outdegree-one vertex, not over a degree-three restriction and not over an unrelated graph model.

`Host.density` is the cardinality of successful ordered distinct leaf quadruples divided by the cardinality of all ordered distinct leaf quadruples. The recursive `qEvent` recognizer identifies induced `Q₄` copies by their first split; ordered sampling is symmetric, so this is also the uniform unordered four-leaf-subset proportion. The star and `Q₄` semantics are proved from actual leaf addresses.

The final closure proves the direct tail characterization of the limsup:

```text
∀ ε > 0, ∃ N ≥ 4, ∀ topological H with N ≤ H.leaves,
  H.density ≤ 1/2 + ε

∀ N, ∀ ε > 0, ∃ topological H with max 4 N ≤ H.leaves,
  1/2 - ε < H.density.
```

The first conjunct bounds every large-host limit point above by `1/2`; the second supplies arbitrarily large topological hosts approaching `1/2` from below. Together they prove `J(Q₄) = 1/2` without assuming the cited external theorem that a limit exists.

## Construction and premises

`Wave4_3.lean` proves the recursive mass inequality, the potential bound, the exact upper value `1/2`, and the finite-host correction. `Wave4_3Bridge.lean` transfers these bounds to actual ordered distinct leaf quadruples and proves the two-star lower estimates. The new closure restricts the upper bound to topological hosts and proves that the two-star witnesses are topological: the lower construction chooses `n > 4`, so the root has outdegree two and each star branch has outdegree `n`, never one.

All mathematical inputs are local Lean theorems. The optional Bernstein-coefficient Python replay is not a premise.

## Ranked boundary

The degree-three inducibility `I₃(Q₄)` is a separate question and is not claimed. No binary-host or bounded-outdegree restriction is added to the unrestricted result.

## Verification

From `formalization/` run:

```bash
./replays/check-wave4-3.sh
```

The replay checks source hashes and rebuilds three local modules sequentially from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. It requires the mass bound, leaf semantics, density correction, unrestricted bound, restricted tail bounds, and final-closure axiom reports; rejects `sorry`, `admit`, `native_decide`, and custom axioms; and confirms that all 25 reports use only `propext`, `Classical.choice`, and `Quot.sound`. No ranked obligation remains.
