# One negative state from the literal bounded-window process

On a closed Skorokhod interval, the left endpoint is fixed by every allowed time change. Its evaluation is 1-Lipschitz even at a jump: no fixed-time continuity, marginal crossing-probability premise, or coupling of the limiting laws of different rooms is used. On [-1,1] the actual bounded triangular-lattice trajectory, generated from original iid site uniforms and the nonlinear GPS clock, has exactly the required negative snapshot as its left-end distribution on every mesh. For each finite family of chart tests a closed hard event and an open hit guard sandwich the literal full-plane crossings samplewise, so independently converging, metrizable finite-room laws recover one full-plane native weak law. A separate deterministic theorem gives the true four-corner boundary gauge on unparametrized quad tests its actual pseudometric and a countable base (not the same as metrizability of the full hereditary state space).

Published input retained, not newly proved: Garban–Pete–Schramm, [Theorem 9.4 on a finite closed time window](https://arxiv.org/pdf/1305.5526#page=52) in each bounded disk, with its compatible state topology and the printed Skorokhod distance. Alternatively, only the bounded-domain *weak* part of Theorem 9.5 is needed; not its individual probability limit (9.2). This source is not inferred by evaluating at an interior time of a longer interval. The absolute raw-clock coefficient is a separate critical-arm calculation. Not an unconditional ranked badge.

## Native audit

Pinned Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Every endpoint printed only `[propext, Classical.choice, Quot.sound]` (or a subset) in a source- and dependency-bound clean replay; no new axioms or proof placeholders.

| Module | Source SHA-256 | Native object SHA-256 |
| --- | --- | --- |
| RingLocalPaddedGuard | `4df1251969323e59f5473d4acfc408a0b405d4e7e52268235a9d4b3e6b31ce6b` | `e27019899868dbca38c7ce9c3726b2267aa785862928b30a61ca16492c2c5772` |
| RingLocalWeakCriterion | `aee143edd7cbd13d52a1fee4bb02b739801bef8eeb02665108ebbe264a11add0` | `40e7c0bfe8ccf5ef31efb37127d6f7ab001d4265dc01303342d263e81d5beb2c` |
| RingBoundedWeakOnly | `68d0846d0ba8afbbe9071d98e6bf571617c6d9c0135c9cc477751c13c2af894e` | `7dc5fb26562a5ff56b86702c382383012de88588279e483fb4e76e0e09251321` |
| RingFiniteJ1Endpoint | `0fbb4278af0bfbe9e4724f8cb277c39bf823d190ce14608095b45c2d3d68b2c2` | `34a5a9fbe0ef0ba855293df166d4d2e81f6628c716e1253774309366aa55a9fc` |
| RingBoundedTrajectory | `52a6e81abdc91355178bdb1690e8713a53203a30e28c097f2a5c0df63f493538` | `381d6723e6e6d6b9c7190f989a99015578c2c1f796dd08825900905101613153` |
| RingLocalGPS94 | `3c062c045667f64d42282341ac241789226514731b01ca2db7392523fa18c9b1` | `ea72343566c66b3543f024aa22d41d3bb74201796018269b6f56d0e534239d92` |
| RingGaugeSecondCountable | `893a3e9c1d216eb7daa9eafb33d7cf274183e5444090dee62a3dbdbf6486dcc6` | `37d335bb9d75289269529de8563fbc9269351c97192eaa90c3b53f07dc684eb8` |
