# The original axial-square switch costs just four joint physical bank arrivals

`original_square_four_prices` uses the very same `boxAround 0 ⌊δ*N⌋₊` as the original switch, on every large enough rough quad with a positive angular gap. It reads four ordinary, unpainted port-to-shoulder contacts on one sample, with a uniform additive tolerance even intersected with any event G. The finite core is not replaced by a conformal disk. The angular collar cost still uses the explicit `RingGap` premise. The algebra of the reduction is exact; the error is only the difference between physical open chart arcs and actual marked bank endpoints.

The general subcore theorem also applies to any connected subpatch of the permitted round collar. Separately, `conditioned_cap_price` charges upper-to-physical crossing deficits only, with no price of the interior crossings or independence assumed. Integer disk replicas realize the physical direction as well as the three angular offsets. No claim is made here that a disk replica has the same positive-radius physical geometry as a general chart, or that the angular cross-mesh comparison is solved.

`RingWireDefs` and `RingDualFaults` are shared front-door declaration files audited by the downstream native theorems below.

## Native audit

Pinned Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Every endpoint printed only `[propext, Classical.choice, Quot.sound]` (or a subset) in a source- and dependency-bound clean replay; no new axioms or proof placeholders.

| Module | Source SHA-256 | Native object SHA-256 |
| --- | --- | --- |
| RingWireDefs | `f8bbf52beab388702f382c44f5e179f797e600f5a1ec5350fd911a9af2a3cb98` | `85cb61ab2cfb01ca17bddc1ca9f8da4f64a7ac8a460e1472b0396e7507d83312` |
| RingDualFaults | `15ab305659e1071c9192e9bc29a855e46f994f190ffe77ee8c7ba2ca4d9c431d` | `c56f0b6cc7456e82eb11bd3a954a5d72e33862e6ef2e33000897cc3bc384d3e0` |
| RingFourContactDefs | `f8e2b705eb9e423e3859c5e5d31457fb0593c268dc6eea7cdd94b9f5672377e0` | `7af57a1541ca5ef84683ccb24930f18e01966f24bb34df233f4dc513a2c593cb` |
| RingDoubleWireTrim | `43966c3e9d587277fb39deb6a6db6115ea59da41e28dafec3a18c599c5a79d51` | `12085d946e5650f04de04ae71a23155e62014e0a679b80c075665781e49b764e` |
| RingPhysicalDoubleWire | `ccc3bf3f6639ac10a95444f6c8d5d3eabd1a696188ed0c55e7faf4ded3169d97` | `2065bc32e95cd0ba81a52295f839cb9ffa2f1cd5d7e6bc83f1dc0f4d15b1217e` |
| RingSubcorePlainArms | `f1012b022e557207804d7b44d4dea3fbc0573dad9e582f46ae3df58f8a0bccb0` | `dac51c279f9879e3d3c7876c91536a4a25fc90d01a44971baf5d72e61c80d9b9` |
| RingSubcoreWireTrim | `4f195d1b9e1c78e7428eb744366c93542ce3dc6d888f6c2191d1263798d159d0` | `94d1296daaaf4269407f8a9c38888d148f701cfb883f4be1c1be442651f29b41` |
| RingSubcoreDoubleWire | `72a2a56a6447c979e1c461f5e12d4ea022e9eeccb45581da6afbd46014c0e44c` | `1d739695603276acaca9ff9f96636a705a007355bf119c75b5cb47eaf3416016` |
| RingSubcoreBankPrices | `7a5bc7e49718be1e56e2611f6bfec58275ab2d0ea64002f88a40cd72aa2a5466` | `571ba5af93c788c93c7111ab2a6c350590413c4e4eacc2e5e2615ce1adf813d1` |
| RingOriginalSquarePrice | `55430cc8731f0bb04adf71ac2a8ece5013909c8d59d56ea02cbe26e0681a6b34` | `236a75f493843cb8e1d3aee8e90e720b6d59657b56e008d13f328e5d8d63a42f` |
| RingActualFourBankPrice | `6fe44ae90d7c96081d93d64c6644d7f95b2840471669cf7b41df3fa764d0506d` | `ebacf3a03ee42bed3078a93b4004499527e73bc92b148cdf9c24a7b9839fcc2b` |
| RingPositiveCapPrice | `c8d5bd0522f0a7f580b5270fa729d1267679563f5809d0481cfabbc066ca1c61` | `707fd667338d13ddc7f90008f30540ef2a6f7b83c8da9b654408832b3858f3bf` |
| RingOrientedDiskReplica | `ae3169e073369671d9c03f1dc33623ebe128378b0e307f6d19174622ef0785b8` | `c71ed3dea96647e1501bfe3973a55166010c718ea9d31c2ff42f71b0a4e981c2` |
