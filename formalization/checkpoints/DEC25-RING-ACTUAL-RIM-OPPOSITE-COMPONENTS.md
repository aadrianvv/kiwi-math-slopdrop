# The summed two-colour boundary price on an arbitrary rough lattice board

On the literal triangular site-percolation board, let E be a patch and F a macro exit with critical open E-to-F probability ≤ 1/4. Split any part of the exposed bank supported in E into arbitrarily many ordered packets (adjacent endpoints may coincide). The sum, over the packets, of the probability of both an open and a closed arm from that packet to F is ≤ 4. The number of packets does not enter. This compares actual exposed midpoint contacts, not near-contacts on an eroded board.

Each ordered disjoint pair of actual differently coloured spanning clusters can serve at most two packets, by alternating endpoint planarity. Distinct same-colour spanning components give disjoint coordinate witnesses for the standard finite Bernoulli BK theorem, hence a geometric multiplicity tail. Flip transports that bound to the other colour in the SAME sample; integrating 2XY ≤ X²+Y² gives the constant. No independence of the two colours or boundary-regularity prior is used. This is a new piece of the angular approach-error budget, not the final two-mesh comparison or a full ranked badge.

## Native audit

Pinned Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Every endpoint printed only `[propext, Classical.choice, Quot.sound]` (or a subset) in a source- and dependency-bound clean replay; no new axioms or proof placeholders.

| Module | Source SHA-256 | Native object SHA-256 |
| --- | --- | --- |
| RingSpanningGeometry | `0632a89daf9d4708f265d7381026c3e7653b6fc9451824a55ac2952e7f0a2a5a` | `c7cb764d5ae3c6dbe7922eec00b63dd5b46c15893a20648327b3d5fba2e48a82` |
| RingSpanningComponents | `fcd598ce80aebede74462b8e1ed4ee3ee1bdf2efff79fad99d01cdfe000a509c` | `8cf8aa722b118b9ac898296879f28c109d462254103e0bc53affa4f6243d53d4` |
| RingSpanningCriticalTail | `a0c333d95004dd17a2bd023437f528ee5fd7081f88c63e454738b8979ac8b6cc` | `b30c87c3ec0daf966237b9b8777f1e7e3f620e0ffe181b698d56cb2d104a981f` |
| RingRimSpanningOwners | `78f4fd630d11e5368776242a03d88e8244a730a7523bdeca7b37f08256359cb4` | `8495e5d7786b4582afdf4b8d986b2a4136f72d6c39121e965e2ce7c8d53952af` |
| RingPacketSecondMoment | `862a8800388b4da2178bbcf3f11e0b8b7e094d09faa34b5909bc37073ca9816c` | `6f5c2db94a76accbf1b5c5cf69f9438cf29fb92c8b84d01fbf73b6f7e1836ec8` |
| RingPacketCountingIntegral | `98df6f62936a84cf97853a1e0afa4da123d300b5185bebcaa860bbf17f34069b` | `854513fddb8126b0d63ea577c9f0011fe490e2c8782beadace712c4224bc7484` |
| RingTrueMixedPacketPrice | `2e990a7884d26b4b76c352122c2ecef66e98066c087ffb7b173e17242f421c5e` | `6c4fbc63fb22bf5512d2880b85d2e202d3871f9508c144e19509053c68282a95` |
