# P26a · Higher generic rigidity without large missing faces

The [ranked theorem](../projects/rigidity-and-middle-stresses/RIGIDITY.md) is
[`KiwiLean.P26a.FaceRing.sphere_rigidity`](KiwiLean/P26a/Rigidity.lean).
For every integer \(d\ge5\), let \(\Delta\) be a finite simplicial
\((d-1)\)-dimensional mod-two homology sphere whose missing faces have
at most three vertices. The theorem proves generic infinitesimal rigidity
of the graph in \(\mathbb R^{d+1}\), at least \(d+2\) vertices, and

\[
f_1 \ge (d+1)f_0-\binom{d+2}{2},\qquad g_2\ge g_1.
\]

The [corollaries](KiwiLean/P26a/Corollaries.lean) include the flag-sphere
case, the explicit form of every infinitesimal motion, existence of a
generic rigid placement, and the bound \(6 f_0-21\) when \(d=5\).

## Statement audit

* [The complex](KiwiLean/P26a/FaceIdeal.lean) has a downward-closed face family containing every singleton. A missing face is an inclusion-minimal nonface. The graph edges are exactly the two-element faces.
* [Reduced homology](KiwiLean/P26a/ModTwoHomology.lean) is defined by parity of coface incidence, with the empty face providing the augmentation. The sphere condition recurses over vertex links, so it includes all face links.
* [Genericity](KiwiLean/P26a/ConeRigidity.lean) means algebraic independence over the rationals of all real placement coordinates. [Rigidity](KiwiLean/P26a/RigidityMatrix.lean) requires each velocity satisfying every edge equation to be a translation plus a skew-symmetric linear map.
* [The edge count](KiwiLean/P26a/EdgeCount.lean) counts unordered edges. The [g-numbers](KiwiLean/P26a/FaceNumbers.lean) are integer-valued.

The proof derives the required face-ring properties from the sphere
hypothesis through [regularity](KiwiLean/P26a/Regularity.lean) and
[lower socle vanishing](KiwiLean/P26a/LowerSocle.lean). It proves the
degree-two anisotropy assertion needed here in
[characteristic two](KiwiLean/P26a/ModTwoAnisotropy.lean) and lifts it to
characteristic zero in `Lift.karu_xiao`. No external anisotropy theorem
is an assumption of `sphere_rigidity`. The affine reconstruction theorem
[P26b](../projects/rigidity-and-middle-stresses/AFFINE.md) has separate scope.

## Replay

From the pinned Lean and Mathlib project in `formalization/`, run

```bash
bash replays/check-top50-progress.sh P26a
```

This builds the P26a modules, checks each source with warnings and
placeholders treated as errors, and runs kernel replay. To inspect the
main statement and its axioms separately, run

```bash
lake build KiwiLean.P26a.Corollaries
lake env lean -DwarningAsError=true --error=hasSorry --stdin <<'LEAN'
import KiwiLean.P26a.Corollaries
#print KiwiLean.P26a.FaceRing.sphere_rigidity
#print axioms KiwiLean.P26a.FaceRing.sphere_rigidity
#print axioms KiwiLean.P26a.FaceRing.flag_rigidity
LEAN
```

The two statements depend only on `propext`, `Classical.choice` and `Quot.sound`.
