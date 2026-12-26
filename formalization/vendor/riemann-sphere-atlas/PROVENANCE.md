# Optional R405 sphere atlas

This directory contains the six-file dependency closure of [Will (Ziang) Li's explicit Riemann sphere atlas](https://github.com/will1491/RiemannDynamics/blob/b3fa37cc0f18a23ea66b654ea3f73eb472129010/RiemannDynamics/Uniformization/SphereManifold.lean). Copyright © 2026 Will (Ziang) Li. The upstream Apache-2.0 [license](LICENSE) is reproduced here. Upstream at the pinned revision has no separate NOTICE file.

[UPSTREAM.json](UPSTREAM.json) identifies each original blob and the SHA-256 of every ported source. Four sources are byte-identical to upstream. The other two retain their original copyright and carry a local change notice: only deprecated tactic names were updated for Lean 4.35. No upstream mathematical statements were changed.

The local theorem `KiwiLean.R405.intrinsic_iff_spherical_lift` identifies finite/reciprocal local readings with intrinsic analytic manifold maps. Its corollary `sphere_rational_intrinsic` covers poles and the value at infinity of an actual normalized homogeneous rational pair. These are Kiwi additions, not upstream claims. This is the sphere atlas only, not a proof of general uniformization, Siegel/Herman classification, or a full R405 formalization.

From `formalization/`, with the repository's existing toolchain and mathlib revision, the named target is `lake build KiwiLean.R405.ActualSphereAnalyticity`. No new remote Lake dependency, toolchain upgrade, or default target is introduced.
