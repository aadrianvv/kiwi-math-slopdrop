# Unpainting conditioned angular and finite component-read experiments

This independent #7 checkpoint is based on work-lean `514ca2d7a8be946620710434503a9a5959f55428`. It changes no existing manuscript, ranked entry or badge.

1. **One actual square.** `RimRead.square_paint_switch` replaces white crossing and failure of black crossing by three *ordinary* connectivity reads on the same punctured configuration: source-to-shoulder, target-to-shoulder, and the absence of a source-to-target connection. It uses the actual finite Cardy quad. The exterior shoulder is the set of neighbors of the square, not assumed equal to every lattice point on the next rim. All three are measurable in the untouched exterior.
2. **Positive prices.** For any finite configuration law and any conditioning event, `RimRead.square_hit_price` is the difference of two joint prices: (both contacts) minus (both contacts and a positive exterior crossing), each intersected with the conditioning event. `miss_price` is its complement inside that event. No independence, product structure or coupling of recolored configurations is required. In particular these identities can be used *inside* the existing annular arm condition.
3. **All finite paintings.** A fixed reference panel of n connected pieces and two marked banks needs at most (n+2)² raw ordinary Boolean connectivity reads. Once its bit matrix and deterministic bank/piece incidences are fixed, the same positive Boolean recursion gives the crossing for *every* subset of pieces declared open. Overlapping banks or touching pieces are permitted; a disconnected clipped piece should instead be split into connected components. `RimRead.network_transfer`, `RimRead.panel_read_exact` and `RimRead.panel_bit_count` are the checked interfaces. Matching individual probabilities does not suffice in place of joint reads.
4. **Relative angular transfer.** The separate `relative_mesh` bookkeeping accepts a different common normalization on each remote mesh: a factor-u error on each signed outcome and the radius yields at most u³ loss in the transferred coefficient. It requires positive arm probabilities, not an absolute lower bound uniform in shrinking inner radius.

This is not a proof of the remaining joint, two-mesh comparison of ordinary crossings on varying marked domains, nor of the common near-critical snapshot. Kernel status: six sources checked with Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, `-DwarningAsError=true --error=hasSorry`. The unpainted positive-price endpoint replays 126 local modules; the finite-panel oracle 27; the relative signed transfer 2. Exported targets report only standard axioms (propext, Classical.choice, Quot.sound).

| Module | SHA-256 source | SHA-256 native object |
|---|---|---|
| `RingRelativeWitness` | `7f568d4e19d96bbfbb9bf1c042863dac3a583cb223c1a93e0b5396b793642f3f` | `5ef9aed4c3d50131cf31b6f74314ef5228898dc723d7d1d4107dbe1a59aa0b93` |
| `RingWiredExterior` | `909dafcc1cc9d9dbae41515a9ee4f28629aca6e9da89cb997bcb777aae12adfa` | `e3ecbe3aff256dfc5b530105be9c53f174c475512370fb19c630091fd2df2d0b` |
| `RingOrdinarySwitch` | `052abd4c061eec55a0e0311977be846cbd9f2725fd17ddec98b446003c511869` | `3ccd5f15ab805d9d0a8ad7a7b104239958ef3342255098de71ef4f970f3b1aab` |
| `RingWiredNetwork` | `9437c135b0ed09d44daf236244b2c8a795c8c19c32471d481e96e61e92fff86d` | `9fd15f5a525bcf49621ee6e5f212f310a355cd225a62820e7c4f3fed7a217bea` |
| `RingWiredOracle` | `5ceeb441cf7264ef86849d85b5267f2c50761a2c98e4c67894c87f5812b7f905` | `29d86ba7285f1b05bc618ae73f9c5066964db25b12b8b30fdd6f74cdb7596116` |
| `RingPositivePrices` | `c717e7c27508117aae48bd16d3789db4e5e7ac44b7ad81da4199747cb9921a9c` | `2684104f93fbdd3116b4ab69d66d550c9b221e24e098b5fb0ef3d66b83a99cef` |
