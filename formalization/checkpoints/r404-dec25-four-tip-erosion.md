# Uniform stochastic erosion of the four physical boundary tips

The native `four_tip_erosion_from_gap` chooses the angular erosion and mesh threshold before the rough domain or marks. For every fixed positive separation, removing these collars from the actual two exposed banks changes the price of **every** Boolean read of all three punctured-cluster contacts by less than any prescribed ε, even jointly with any arbitrary same-configuration event. There is one genuine critical near-tip arm charge for each of the four endpoints; the outer radius is allowed to be arbitrarily small at small mark gap. None of the three contacts is assumed independent. The only probabilistic input is Kiwi’s native single-scale `RingGap` (its older exact supplier can be supplied separately). This is an outer-endpoint result, not uniform convergence of the two-mesh continuum law.

## Native audit

Pinned Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Every endpoint printed only `[propext, Classical.choice, Quot.sound]` (or a subset) in a source- and dependency-bound clean replay; no new axioms or proof placeholders.

| Module | Source SHA-256 | Native object SHA-256 |
| --- | --- | --- |
| RingTipScales | `3be45d68e197aa5a357c929da5b77a6634244b3bce72a3574153c273469cc22c` | `98b1c786a3270b8c9138bbcc6e1489163a42d88232cc5eca9a85effd7854bb18` |
| RingBankEndpointTrim | `afb536c5b0d88cfbcdeb557b5a744f505e378f7a6e57112513d693167187ad2e` | `f05bf02324b0d594d6ad9a0f5a264d14f90963815551933aa7aca8b743ae9f37` |
| RingUniformTipArms | `a082273da818d8654cb55ae96d81b989c73134cc8a19e372de30d8a1a4ebb86a` | `f2a20e8a8be7b5d94bda38a462c208c25c116c402e513fd094693cede10c61db` |
| RingBankGap | `66e56989c1123aa8e923fc3a64a27f7049a207f4e3e4ec21be05bea5bfa7ed9a` | `e52c47ce056d6a99555622a2299c6d89de4d063a8866b28318b9c37209184c43` |
| RingShoreAway | `519c7a913de1dd7852e39a4d68c9baf9511e14c25d2e01778d703e6a81c39995` | `a0e809f8cc441b5ca7ccb8e794b0fafbc187b5af9c25364875b36124457278fc` |
| RingEndpointCharge | `26cce2d9bea14c2f7792597d7267c06da5a8a794531f3ecc12169d232dac4fef` | `4d640f0db038ad4497c72914144ff6625998915f10ce493a6d6869132d27b65d` |
| RingPortPanel | `584015a27ee981476b76c786b863e87d00cb0b0fa3aec463013c697830717f69` | `6c52b03700ad52ae910eda4e069a6902963234925f03b12bc3bff56add7e0653` |
| RingLiteralTipCharge | `e193471c17f242f9c8d766bde7c7aee86a7081feb3b5787f18512a731c7a969d` | `da215ffe0aa1268c1bcb29a7897a301fa2ee447584d4b0d06a54ccf449e063dc` |
| RingPortTolerances | `2dfde0c3079ebf76ad731405e435faffad33d1d3db89f16140847f775a0c5fac` | `121eefb30dd00fa2096440c0f75b0449c5af3b7676c7b6c929a44b20c84af204` |
| RingFourFaults | `7001df330468978e901e58c5a83320f2ed44b97f000ae038aec1bb18eb71bbef` | `ecf57682ded515101d6ada67ea420a8c7d2f4eee1b68648e11db41444ff59ea5` |
| RingFourTipFromGap | `ccf4a311e280c0e729a2ae3aefab38826af3f4bd10c0078145fd38bd50be444d` | `0e226265edd252dd8dbf15c658cf1ff38969a58f4131a1ef645a6f5623e05e0d` |
