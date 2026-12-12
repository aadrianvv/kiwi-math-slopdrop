# P3a: positive-weight existence theorem in Lean

This replay bundle contains the kernel-checked necessity and sufficiency of the positive-weight existence criterion for Sárközy–Sós Problem 7.1. The conclusion concerns positive ordered representation counts that are constant at **every sufficiently large integer**. It does not classify the attainable constants, onsets, or the mixed-sign problem.

- Main statement: `KiwiLean.P3a.positive_weights_eventually_constant_iff` in `proof/SingleMassDirection.lean`.
- One-weight boundary case: `KiwiLean.P3a.single_weight_iff` in `proof/P3aSingleWeight.lean`.
- For a list of length at least two, the weights must be distinct powers of a common integer base greater than one, include 1, and have an exponent set tiling a finite cyclic group. The digit construction proves the converse.

Both entry points printed only `propext`, `Classical.choice`, and `Quot.sound`. The P3a modules were checked with warnings treated as errors. No native-computation axiom or external numerical certificate is used.

## Replay

On a Linux host with Python 3, Git, and Lean 4.35.0, use a mathlib checkout at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Populate its build cache (e.g. `lake exe cache get` from that pinned checkout), then run:

```sh
bash replay.sh /path/to/lean-4.35.0/bin/lean /path/to/mathlib
```

The script compiles the necessary import closure of the pinned [Subspace Theorems](https://github.com/rwst/Subspace-Theorems/tree/e345643c2531c6902c38d316c3490f5b55b182cc) library, the constructive modules from [KiwiLean](../KiwiLean/P3aConstructive.lean), and the combined proof. The first stage fetches that upstream source over the network. The source patch in `upstream-patches/` marks the four files adapted for Lean 4.35.0 and the pinned mathlib version. The upstream work is by Ralf Stephan and licensed under Apache 2.0; its license is included. The final commands print the axiom lists again.

No compiled artifacts or Git history are included.

This separate replay is not part of the default KiwiLean build.

See the [supplement checkpoint](SUPPLEMENT-STATUS.md) for the finite digit-state
results used toward the constants and onset proofs.
