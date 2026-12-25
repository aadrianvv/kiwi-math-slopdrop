# Audit C3 scope: sharp closed-neighborhood maxima

Status: ✅ `KiwiLean.AuditC3.sharp_ratio_kernel` proves the complete ranked statement and passes the strict 127-module cold replay with 79 allowed-axiom reports.

## Ranked statement and Lean semantics

For every finite type `V`, every `G : SimpleGraph V` with decidable adjacency, every proof `G.Connected`, and every `2 ≤ Fintype.card V`, the unconditional theorem proves

```lean
expectedDistinct G / (Fintype.card V : ℝ) ≤ 81215 / 144144
```

and

```lean
expectedDistinct G / (Fintype.card V : ℝ) = 81215 / 144144 ↔
  ∃ n : ℕ, 5 ≤ n ∧ Nonempty (threeLeafCycle n ≃g G).
```

`expectedDistinct` integrates, over independent uniform continuous labels on the unit interval, the actual cardinality of the vertices that strictly maximize at least one closed neighborhood. This is the manuscript’s continuous-label model; ties have probability zero, and the manuscript explains the equivalent uniform-bijection labeling model. `threeLeafCycle n` is the explicit simple graph on `Fin n ⊕ (Fin n × Fin 3)` whose core is `cycleGraph n` and whose each core vertex has exactly three pendant leaves. The equality witness is an actual `≃g` graph isomorphism.

The older `sharp_ratio_iff` required a `Certificate` premise. The ranked closure does not: `checkedCertificate` constructs the shared rational potential table and supplies both certificates, and `sharp_ratio_kernel` applies the general theorem to that checked certificate. All 744 medium reference profiles are discharged by `decide +kernel` in 93 separate batches. The low-profile tree proof checks its search and pruning rules and assembles the complete low certificate in the kernel. No Python output, native computation, published inequality, or external finite certificate is a premise.

## Ranked boundary

This proves the exact universal constant and the complete equality classification for every finite connected simple graph of order at least two. It does not claim the prior coarse Bogdanov `3/4` result as new, classify disconnected graphs, or extend the sharp constant to other neighborhood statistics.

## Verification

From `formalization/` run:

```bash
./replays/check-audit-c3-cold.sh
```

The replay checks all 127 source hashes and rebuilds the complete local import closure, including every certificate batch, from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. It requires axiom reports for both `checkedCertificate` and `sharp_ratio_kernel`. All 79 reports use only `propext`, `Classical.choice`, and `Quot.sound`; nested Lean comments are removed before the script rejects `sorry`, `admit`, `native_decide`, and custom axioms throughout the closure.
