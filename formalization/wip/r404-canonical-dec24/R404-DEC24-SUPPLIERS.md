# R404 (rank 7): December 24 native supplier checkpoints

This is a work-in-progress branch, not a verification badge for the ranked theorem.

The endpoint is `nearCritical_profile_with_derived_critical_tail`: it proves the original
exact cluster-size profile, rapid decay, all scaled finite differences, positivity,
the critical tail normalization, and uniform relative equivalents, **conditional on**
the remaining spatial, reference Fourier, rectangle, and positive-record inputs.

## Checked bridges

All listed native receipts use Lean 4.35.0, the pinned Mathlib version,
`-DwarningAsError=true --error=hasSorry`, and the ordinary transitive axiom set
`[propext, Classical.choice, Quot.sound]`.

| Module / theorem | Exact closure | Checkpoint |
|---|---:|---|
| `Dec24CanonicalShieldTwoStrips` — literal open and reflected-closed shield tests from native strip windows | 148/148 | 2ee02e000eec9d3d3d8abb4623f3591c7cc33c22 |
| `Dec24CanonicalFixedCircuitInputs` — literal fixed-circuit inputs including microscopic annuli | 165/165 | 422b600da8b09529c14edefc489fd77335e54a59 |
| `Dec24NativeFisherSuppliers` — reference and compact-window shell Fourier bounds from ordinary FISHER inputs | 124/124 | 3f97bd79d6336eaca05b3b9be0144c6853aac5c6 |
| `Dec24ReferenceFarBias` — all noncritical parameters from the punctured neighborhood | 87/87 | e706f670c50cbc9787afb34cf52ac84745ebcb12 |
| `Dec24FiniteRadiusFromCritical` — common finite-radius power estimate inputs, using the critical disk law and reference rectangles | 97/97 | b9383b334d1179ef434639ac7370f6e91f915197 |
| `Dec24SpatialCutoffArm` — common finite-scale root-arm bound for every fixed spatial cutoff and arbitrary moving near-critical paths | 150/150 | fd2586a97c008967209a3affaf8e15ba4588086c |
| `Dec24DiskLimitFromRank16` — exact prefix projection of the disk prefactor of the existing rank-16 theorem | 47/47 | ac289a3c0e9e263a255498feb75c04beac7ddb54 |

The independent ordinary FISHER supplier is verified at
082a65679123348c2fc652d5c00c989bc0ba808a (175/175 exact closure).
Its hypotheses are ordinary published near-critical strip, arm-comparison,
characteristic-length and critical normalization statements. It is not a Lean
proof of those cited papers themselves.

The rank-16 final theorem lives in the optional R398 tree. Its proposed direct
link is stored as a `.lean.wip` file: the native prefix projection has passed,
but the large optional donor closure has not been freshly replayed in this
checkpoint.

## Integration and remaining work

The small interface files extract unchanged definitions from the older
spatial, reference, and shell modules. During integration the latter must
import these shared declarations, rather than define them again. A receipt
is tied to a source and dependency hash; historical receipts do not validate
subsequently edited imports.

Still needed: all remaining original published input theorems (not merely
typed structures), a common actual scaling-limit state for arbitrary moving
normalized biases, cofinal good Euclidean outer cutoffs chosen independently
of marks, the original occupation-area bridge and actual positive record
assembly, and a fresh strict closure of the final literal ranked statement.
No extra axiom or `sorry` is permitted in a full green endpoint.

