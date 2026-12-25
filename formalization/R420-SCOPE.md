# R420 / P26b · Natural affine reconstruction in every even dimension

The ranked theorem in [AFFINE.md](../projects/rigidity-and-middle-stresses/AFFINE.md)
is represented by the two unconditional endpoints in
[KiwiLean.R420.NaturalAffineComplete](KiwiLean/R420/NaturalAffineComplete.lean):

- `KiwiLean.R420.full_natural_affine_recovery`: if $s\ge 2$, $d=2s$, the
  given real vertex coordinates have full affine rank, the exposed-face
  complex is their convex simplicial boundary, and every minimal nonface
  has cardinality at most $s+1$, then the first affine stress space is
  exactly the span of all order-$(s-1)$ derivatives of the middle affine
  stress space.
- `KiwiLean.R420.full_natural_affine_reconstruction`: under the same
  hypotheses for two labeled configurations, equality of their middle
  affine stress spaces yields an affine equivalence taking every given
  vertex of the first configuration to its corresponding labeled vertex
  in the second.

The Lean predicate `Boundary` uses the full set of exposed proper faces
of the given finite coordinate rows. The statements make no genericity
assumption, and do not claim generation of *every* lower stress order.

The classical polytopal Hodge–Riemann and hard Lefschetz dependency is
also proved inside Lean by
`KiwiLean.R420.polytopal_hr_all`. The construction starts with an actual
centered physical simplex, computes the signed index change at a genuine
circuit wall even when live vertices change, transports along a finite
positive-support chamber path, and passes to arbitrary actual simplicial
realizations using normalized trace and rank-stable inertia. It is not
an axiomatized Hodge–Riemann input.

## Replay

From the repository root:

```bash
bash formalization/replays/check-r420.sh
```

The replay uses the repository's pinned Lean 4.35.0 / Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The exact repository-local
dependency cone is listed in `replays/r420-modules.txt`.

All 258 project-local sources have native objects and their exact Git blob hashes match the immutable proof commit `d93319c327f1c83ff2acfa7f566b9ba10e3534af`. The endpoint independently passed Lean kernel replay. The three exported theorems use only `propext`, `Classical.choice`, and `Quot.sound`. See [the source/object audit](audits/R420-FINAL-CONE.json).
