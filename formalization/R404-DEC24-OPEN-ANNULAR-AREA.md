# R404 — literal open-face GPS annulus, no area covariance

GPS define the inner face of a proper annulus as the **open** bounded component of its complement ([§4.1](https://arxiv.org/pdf/1008.1378#page=40)); [equation (5.2) and Theorem 5.1](https://arxiv.org/pdf/1008.1378#page=68) give the critical-state/area law. The finite area in `originalOpenRecord` counts centres strictly inside the inner disk whose open cluster of closed hexagonal tiles meets the outer circle. It does **not** substitute a closed inner disk or presume the two measures agree.

`actual_open_gps_cell` proves that this joint single-annulus weak limit determines the state together with its actual mass on any Borel cell with deterministic compact Lebesgue-null frontier in the observation chart. The first-moment proof is by domination by the closed-disk count, not equality; no conformal covariance, noncentral grid, second moment, or signed area input is required. The marginal statement is joint with the original input state. Rank 16 supplies the positive all-mesh square normalizer as documented in [its provider note](R404-DEC24-RANK16-AREA-PROVIDER.md).

Two recovered older finite-observation modules identify the physical site centre and the Dirac sum pathwise, not just in law. The finite spatial stencil, microscopic-to-profile global comparison, and native proofs of the genuinely published percolation inputs are not asserted here. No full-row badge.

## Native receipts

Lean 4.35.0, mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; strict native replay with warnings as errors, no sorry, and standard axioms only. Source and direct-input-bound compiled object SHA-256:

| File | Source | Object |
| --- | --- | --- |
| Dec24GPSOriginalCellContinuity.lean | `526ee54246eb5c1bbe00952c69aaf66f1e46c2355ac0b6afd714f416e741b3a1` | `066bcfd8bbcef0976f30e74c56320eacba4208ea769427d457fcbd3de0a4e637` |
| Dec24GPSOpenAnnulus.lean | `48031362f7f04d35daad75c015a15d89d184eed484246cf5303c3b548bb97fff` | `b2df570c5e799fa753d2a81292ed78c997671cdeb26d920d93bbadf23c2e412b` |
| Dec24GPSScaledCentre.lean | `79f52c8c8b8c2a06bcc0d6cf83dd4b16d1c9b72d5d518ccab27084a7cca24858` | `3554a46ad9f52241793c09e7f45c64dde600f6488ddcd5c8d8a543dfa699cd9d` |
| Dec23PhysicalOldCircleRead.lean | `7dec9614dfe6b32a87ee823f53f53f40e919f7bb9faad44e435894fe941a73a5` | `06d15c8cddbaae83b1ed67b2efca166e91bdb47e09ba5c8ce5330e0edf421b1a` |
| Dec23AreaAtomTests.lean | `bd3da4088c7dc084e26bb843af9657318811fbc5bc3d4f0f020446eb9460b64f` | `7bad23fcf42e958a8f768aedc23e88ebc68da111910162ee1dc9dc5cd286a089` |
| Dec23SparsePairMeasurable.lean | `54576959f4ba21aa52ed36b4ee07c08c5bf0834320324898b5bac826cf78a1ef` | `872331c49ba3f9549401add07507b7c412b19b0df6dd3bbe679c189885b3d120` |
