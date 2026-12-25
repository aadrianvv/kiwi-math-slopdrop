# R420: global chamber proof ingredients (partial)

Strict compile and kernel replay of isolated modules under Lean 4.35.0/mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; all printed theorem axioms listed below are only `propext`, `Classical.choice`, `Quot.sound`.

| Module | Source SHA256 | Native object SHA256 |
|---|---|---|
| GenericWallPath | `7273045195114057fe89bb4043ca6419b0393076dcd600618649babde73ec55c` | `5a265f02e93bf958727014d2a4d653312b0dfabb812af1c83cfc2a5d5e98883f` |
| GhostHomogeneous | `4649eb42ffd1c9f71447e9513150d7658eb7763c8c971bce2cc95b38dc8ed5d3` | `fa64e878d13aaa879009eacaff1a8390de98223e83b05ac1b472d4f0308e7e28` |
| CircuitFaces | `d76bd168c58203c45eed5909fcef30306f55af69f31a5535e45f86d58c56f30a` | `def25539e6463968275d065f9dc044bcb9602b310ca28ece3ad7c8530935f562` |
| CircuitInterior | `e5f3bc527eed4f5db9cf9edb8a90e3b3e9828104c62536d31368d7b0d2489c6c` | `43e4711251056975c99e49a5cc54094f482083d32d12f8f765b056140a577a30` |
| InitialSimplex | `8d1dd63cc2c2e8e1cb9673e1916d3150ea7b46f921f5f91f9f6300bf38698c1d` | `08bbc042a8fd1ec436a068c680c5d8716912771992955f996e36980444fcfbfd` |
| SimplexSupport | `87d970d3fc480e39d90895acd96499cf01253dd964afc3f5b0f0d9d0a9c1ffc3` | `9996608b63fe2a89314fb0e6d65795fcb380b836c4d5d280d16253461bec3676` |
| BaseSimplexHR | `9a7e7781867fc512dac000b53a8f956647194e12ddf8975f74dcaae869a6f801` | `d843dbf4bd80b0012158ed7e2acacf326b6f333741051085abbf50a69aa4a292` |
| ShellFaceWeight (extended) | `056902896ef73ed9323d8bab04b6fbc162501c4d6815400a7ac2a60081195856` | `bb337b5eab0d03ac2fdb00a66ed547205319e090baea8cc5b609c818ee244a79` |

These supply generic two-segment wall avoidance, ghost-variable homogeneous transport, exact circuit face differences, positive simplex start and support construction, and primitive sign in a rank-one graded algebra. The actual natural-coordinate reconstruction and its odd-dimensional Hodge–Riemann endpoint require the remaining global chamber assembly. No ranked badge is changed. DirectionalInertia and FlipInertiaCount also passed strict compilation and standard-axiom checks; their original kernel replay was interrupted by a cloud reset and is to be rerun in the actual combined closure.
