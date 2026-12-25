# R404: physical conformal collars and extremal comparison

These are reductions for the ordinary critical four-arm amplitude, not a proof of the full ranked statement.

- `native_paint` and `native_disk` apply the quadratic chart bound of the literal marked lattice domain to both sides of each connected solid square / round disk footprint. There is a genuine inner site-approximation error on the triangular mesh as well as chart distortion; no identity affine chart is assumed.
- `all_patch_collar` works for any finite panel of actual solid white/black switch events. For a nested menu of k collars, one index works simultaneously for the panel outside exceptional mass at most (number of reads)/k times the mass of **any** conditioning event G on the same board. In particular two arbitrary, even configuration-dependent, patches squeezed inside the chosen collar can replace one another. It does not assert uniform regularity at a pre-prescribed collar or convergence across two meshes.
- `extremal_coefficient` is an abstract sharp-threshold consequence of one-sided propagation and a positive uniform lower and finite witness upper bound. Below the threshold the bound eventually holds at every fixed angular slack; above it every sufficiently small fixed slack eventually admits a counterexample. This is a threshold for lower bounds, not an absolute radial arm prefactor; its direct physical specialization is separate.

Strict Lean 4.35.0, mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All printed endpoints list only `[propext, Classical.choice, Quot.sound]`.

| Module | Local import closure | Source SHA-256 | Checked object SHA-256 |
|---|---:|---|---|
| RingNativeChart | 217 | `8527d5b1d15fe119fb8a9b7f09ab5ed89e3d0a23a81756205e12be9bfce7c24d` | `7789d0be54660404382724ca9a43e8bc48c480eb47e1c075ec9cd2493ed14031` |
| RingExtremalCoefficient | 1 | `5311b1098fb8a06c59ed833f74eed60e5c5efd71cea13fc5f4830ae0880140a0` | `c411ff67ca7053fb57dc407559f843ce38f0d2a6d7b0845214800954f4b0c40e` |
| RingAdaptiveCollars | 1 | `827465e62304bca68a0211fbb89c8052097f8cf30ca549413d54f70b3304c258` | `632b529c983b38cd4840b2c26e3f86754fb50b29eead6443ac1312a182e92a73` |
| RingPhysicalCollars | 128 | `376cfb0cd03726801030009476735c8e98f27119814d23722d6dc13706750026` | `8aacc1ce3a0af7b99ae33d2a217bafdcf4d6acd41f91246ba7fe7379c468feaf` |
