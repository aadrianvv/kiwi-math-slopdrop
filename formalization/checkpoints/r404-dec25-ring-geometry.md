# R404: disk and paint geometry in marked charts

The solid square is the lattice square in axial coordinates, not a Euclidean square. Its physical sites and the Euclidean disk sites are identified exactly by `captured_paint` and `captured_disk`. The two-sided Voronoi union collar costs at most three physical units for the axial gauge, one for the disk.

`chart_tiles` then transports the entire actual tile region, in both directions. At gauge size s, chart scale R, linearization constant H, and gauge constant K, the interior uses (s−K)/R − KH[K(s−K)/R]², the exterior (s+K)/R + KH[K(s+K)/R]². The reverse inclusion is proved using continuity of the inverse on disk rays; no inverse distortion bound is postulated. The uniform near-origin chart estimate is already `PivotalAngle.project_error` on the base branch. This is geometry, not yet a comparison of the actual percolation probabilities, and not a completion badge.

Lean 4.35.0; Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. `RingChartTiles` has 30 dependency-bound source receipts; true physical site/collar targets report only propext, Classical.choice and Quot.sound. New source SHA-256, native object SHA-256, seconds:

```text
KiwiLean.R404.RingGaugeSandwich	d58d350f83f76c7d3d0fcc964357376e31709bc16f66b4bafc1b7af9ebae7a52	2ede68235402a45e76430ae26ec11e8eb82302f886d25a568a9a68c17e2ebda6	3.216
KiwiLean.R404.RingChartGauge	0418880219e23735c25fc99e9c53510a0195daee4b9ce6c467b8825e46ca8b69	b2a0d55ed3d7b4547e7725f4bcb8355de2dc1607d5d8152d3d23cb07e128b3bf	2.522
KiwiLean.R404.RingAxialGauge	24a04e274b2099aabf75d9ad227bf4a1ea68d72c3592382a914bcfb9d610390e	80cbdcb8f3bd3ec33e93ee85f782b21547f30642d51f2100429ab6d44f60fc7b	3.337
KiwiLean.R404.RingGaugeTiles	88ef232df8bef17c06270cb541cbbf24ec6e7f0d9d8b01b228f7e4bcf9cd7dcb	6bc31d9d206a8c10162432972b0b18365edc1dd29b5ee09a221735efa861dc5d	3.544
KiwiLean.R404.RingChartTiles	6456c3b2c4ec6a7164ca70767f2f8b94373d50450e59b7dac6f8af5438ce66a9	2f4acc6504b13eecf4281b071a01ab4339d48a8daab8e7dd8f68aad46eedddf8	3.117
```
