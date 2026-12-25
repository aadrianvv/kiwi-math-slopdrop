# Uniform two-way Whitney room inclusions up to the true rough boundary

For every physical tiled Jordan domain with its actual normalized Riemann chart D, every interior center u and 0<a<=1/2048, the image of the round ball of radius a(1-|u|) contains B(Du, a*c/4096) and is contained in B(Du, 4096*a*c), where c is the Euclidean clearance of Du from the *actual* domain complement. The numerical constants are independent of the rough board, the center and its distance from the circle. The reverse bound follows by lifting the omitted unit-circle point nearest to D^-1(z) in the physical clearance ball. This controls the geometry of positive-aperture rooms near prime ends; it does not prove a two-board crossing comparison or justify a green badge.

## Native audit

Pinned Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Every endpoint printed only `[propext, Classical.choice, Quot.sound]` (or a subset) in a source- and dependency-bound clean replay; no new axioms or proof placeholders.

| Module | Source SHA-256 | Native object SHA-256 |
| --- | --- | --- |
| RingWhitneyScale | `90986dd544d1af71599f8d442c3dc69cbb1caf07970ae4a91776ec0f99b0e9f1` | `b04399613aabc5b7f8c33daa57fc0b4eb09bc7edf3182274552fd9f01091ac5b` |
| RingWhitneyInverse | `aa9b1e16e652b37f46ea1eadd1100c2f2349a3370771e4d76d76f98a47410b75` | `59672980feacba29c35396c28dcac31caa79a6a88e6275ad884260d404345c57` |
| RingWhitneyRoom | `e7f4a9159be84f0a2111bf98668bd355ae72f953021b0a0db157de22c1156ae6` | `2a9cdf59eb2cd76bed3daac7ac55bf31d562bb93a19806f4c8d1d2d85b9a3081` |
