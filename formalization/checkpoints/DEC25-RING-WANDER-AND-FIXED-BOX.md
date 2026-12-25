# Two uniform localization estimates for the actual four-arm panel

`uniform_rim_wander`: given the ordinary source `RingGap`, every fixed angular trip b and tolerance has a common small collar width and scale threshold for which the cost of any open path running that far entirely inside the inverse-chart boundary collar is below tolerance, uniformly over all finite hole-free rough boards. A fixed grid of sentinels is chosen before shrinking the collar; there is no growing union bound. This does not yet compare different jagged domains. `fixed_box_error` gives a joint bound for *every side event* and *both original site colors*: the four-bank contact error after truncating at physical box radius B is at most twice the actual critical-box one-arm probability from a+1 to B if the painted square fits in radius a. The two estimates are separate; neither asserts the cross-mesh ring price.

## Native audit

Pinned Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Every endpoint printed only `[propext, Classical.choice, Quot.sound]` (or a subset) in a source- and dependency-bound clean replay; no new axioms or proof placeholders.

| Module | Source SHA-256 | Native object SHA-256 |
| --- | --- | --- |
| RingRimLines | `12eb0bf8f3f6976aff00ac790fee4d51f0d0aba7791400867bab35eff45ecff2` | `3fd979e0dc7118652c8bb9865776b56c36812ad7a24590df52c568acbf3b433c` |
| RingRimSentinels | `697cdff5884bcfacd0bce1dcaef1c5967d2210354a25aa37b9ca6763809f8a2e` | `d6a6d2f71cbe7b3489eca247140c04e640cda88df624a4156919d3c770677d86` |
| RingRimWalkGrid | `ac76619180aa3bc279cc8e4c57b4ef3f19de11cec462dda13fbb27c61a489110` | `6222bb4bd156e9c5a535c2f0ad19e9e38d172a61c76eecb5d334bf208dbbe684` |
| RingRimWander | `4ca97bc01b2247e4e3c5a291942190ea426275371746f16e69d39cb0b35043ec` | `52ca5f82a1d1cf99edd03c0f1b008dc59f0de68a76978d20c8ca0f94918e32fa` |
| RingFixedBoxError | `e812f5866a6dd27e5bf2bb235a516aa747c13d2023284d78b821f98b35a2da28` | `0b8187d419da1d2ab1223e1d56f9d1a0f575b6014d5aa311125e9bd591510c40` |
