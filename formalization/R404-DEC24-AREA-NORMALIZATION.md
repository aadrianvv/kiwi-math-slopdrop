# R404: reading the GPS area normalization on physical meshes

This checkpoint concerns the *single-arm area* normalization in the finite cluster stencil, not the four-arm near-critical time scale. It does not by itself establish the ranked theorem.

## Two published normalizations, one microscopic pair

At mesh `1/n` the triangular-lattice sites `(0,0)` and `(2n,0)` are a physical distance of two apart. [Garban–Pete–Schramm, §2.1, §5.2 Proposition 5.3](https://arxiv.org/pdf/1008.1378#page=71) divide their open connection probability by the square of the *one-arm probability from the origin site to the unit square*; the limit is some A>0. [Camia, Theorem 1.1 at n=2 and the event definition in §2](https://arxiv.org/pdf/2203.08167#page=9) normalize the same connection by the probability that the *union of closed hexagons of the open origin cluster meets the Euclidean unit circle*, squared; that limit is some B>0. No equality of the two one-arm probabilities is required at any mesh.

`Triangular.AreaAmplitude.published_area_amplitude` proves that if the centre-radius-normalized arm has positive limiting amplitude c at exponent p, the original GPS square normalization has absolute limit **c·√(B/A)**. This converges at *all* real inverse lattice scales, not just integers, by nesting and an integer squeeze. Use p = 5/48 for the ranked application. The original continuum two-point results remain explicit inputs to **this route**. A separate route via R398’s own four-direction polygon theorem is being tested; not claimed here.

The R398 input is available without a new probability conjecture: the [optional verified rank-16 theorem](optional/r398/KiwiLean/R398/SharpOneArm.lean) returns `DiskPrefactor c (min η 1)` with c,η>0, and [DiskPrefactor.limit](KiwiLean/R398/DiskNormalize.lean) gives exactly this centre-radius law. DGLZ's planar *polychromatic* four-arm sharp theorem is not a citation for this one-arm statement.

## What was proved about the physical hexagons

- The entire closed-hexagon union of the open origin cluster is preconnected, whether or not the origin is open. A nearest-neighbour edge gives an actual shared midpoint of the two closed cells.
- For every nonnegative radius, the true circle-arm probability is between the radius-r and radius-(r−1) centre-arm probabilities. These event inclusions, and the transfer of the leading constant through them, are checked.
- The physical unit square is in orthonormal Cartesian coordinates, not in the triangular lattice basis. Contact with the rim from the origin is equivalent to reaching an exterior tile, including tangencies.

## Replay

Pinned Lean 4.35.0 / Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; strict warnings, no `sorry`. The two entries used only `propext`, `Classical.choice`, and `Quot.sound`.

| Module | SHA-256 source | SHA-256 native object | Native compile |
|---|---|---|---:|
| `Dec24GPSCommonTwoPointAmplitude` | `36b09e69e07304e59f0d2a2310b0d4f642db2c377f9b85ece2cffad9d99266c2` | `b21a7f63c6ce21acbe6cd68d9e204e760701dc47d982594050be96f15a9336f8` | 3.342 s |
| `Dec24GPSLiteralAreaAmplitude` | `fba654b38004cdd68dfa03b576e22c88e81f6d2fd3d871433ccf3c7943578edc` | `5d4800187ddb9592442b3ad7e9151f6aed60c854dbad28dae54164aacecd8a14` | 4.058 s |

Within a checkout at this commit, check the two modules in order with the branch's pinned `formalization/` environment. No update to `main` or to the R404 completion badge is implied.