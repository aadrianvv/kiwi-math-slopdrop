# Lean verification of Nill's large-width local Ehrhart conjecture

From the repository root, with the pinned toolchain and Mathlib available:

```sh
bash formalization/replays/check-wave1-1.sh
```

The replay rebuilds only this proof's dependency graph from an empty project
cache, against the repository's pinned Mathlib cache. It treats all Lean
warnings as errors. No finite computational certificate, external proof
premise, or independent replay is needed for either theorem.

## Checked scope

- `KiwiLean.Wave1_1.local_ehrhart_real_roots_large_width`, in
  [ActualRootTheorem](../../../../formalization/KiwiLean/Nill/Wave1_1ActualRootTheorem.lean),
  starts with an actual full-dimensional finite lattice hull. In each
  positive dimension, a width threshold independent of the hull ensures
  that all local Ehrhart coefficients in degrees 1 through the dimension
  are positive, and that there are exactly that many distinct real roots
  including zero, with every other root strictly negative.
- `KiwiLean.Wave1_1.actual_local_ehrhart_width_asymptotic`, in
  [ActualAsymptotic](../../../../formalization/KiwiLean/Nill/Wave1_1ActualAsymptotic.lean),
  proves the uniform coefficientwise inverse-width upper error estimate.
  It normalizes by lattice-relative volume (not the dimension factorial
  times that volume), so the comparator is the shifted Eulerian polynomial
  itself. Dividing both sides by the dimension factorial gives the
  normalization used in the written proof.

The definition starts from ambient lattice-point counts and the actual
exposed faces. The signed face sum uses the ordinary Ehrhart numerators
and the dual toric interval recursion. The proof checks exact ordinary
numerators by lattice triangulation, affine charts preserving all face
counts, the inverse-width facet volume bound, and the toric flag bound.
It then transfers the coefficient estimate to simple real roots.

- `KiwiLean.Wave1_1.local_ehrhart_inverse_width_is_sharp`, in
  [SharpWidth](../../../../formalization/KiwiLean/Nill/Wave1_1SharpWidth.lean),
  verifies sharpness in every positive dimension. For each integer m ≥ 2
  the standard simplex dilated by m has exact lattice width m, normalized
  volume m^d, and a normalized coefficient error of at least 1/((d+1)m).
  The proof counts the lattice points of every face via weak compositions,
  evaluates the ordinary numerators at one, and proves directly that all
  dual face intervals have toric g = 1.

This formalization answers Nill's Conjecture 1.3 and establishes the matching
inverse-width lower rate in §4.4. Nill's simplex case and ordinary Ehrhart
result remain prior work.
