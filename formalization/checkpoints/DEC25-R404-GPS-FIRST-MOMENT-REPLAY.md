# The unmarked GPS critical pivot measure calibrates the actual square-arm amplitude

A fresh exact 185-module replay of PivotalTest.square_amplitude_from_raw_gps (unchanged target SHA-256 ee2d3cd490240d5c2c2f5c338caa453ad3855e78544638b72335e584195fbf12, object ddabf430be1e5d7ec99efefc97a07f04a71459b48211d2a7fcc092b52ac0a417). The two prerequisite fixes qualify Clock.weight rather than the unrelated R398.Arm.weight now in scope; no definitions or theorem statements change. Starting files' git blobs c1163e64f10eaf4e60d0c354aef205be2fceb4d1 and 9090a50c112b390387c40525f3e68dd31b269dfe respectively. The square constant is obtained from the one-hex disk equivalent by the weak law of the unmarked critical pivotal measure on a single fixed annulus and a second moment on one interior ball, without identifying disk/square amplitudes. See [GPS Theorem 4.3 and Lemma 4.5](https://arxiv.org/pdf/1008.1378#page=40) and [DGLZ Theorem 1.3](https://arxiv.org/pdf/2205.15901#page=4). The cited inputs are explicit theorem premises, not native proofs of DGLZ or GPS.

## Native audit

Pinned Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Every endpoint printed only `[propext, Classical.choice, Quot.sound]` (or a subset) in a source- and dependency-bound clean replay; no new axioms or proof placeholders.

| Module | Source SHA-256 | Native object SHA-256 |
| --- | --- | --- |
| Dec23PivotalFixedCircle | `b32d129bff46775d727412326621b5fdd4ba7c2ec2368332d55251724b84afec` | `bb61f75cdcc42422b9113288c9eace4c9dfb76edebfc07d5f6d81b4aede702df` |
| Dec23SquareAmplitudeFromPivots | `e2f3723ab006fc2d9eb45f0c5a8c0634caf74128f45eaa8e96762d6ff18e82d9` | `798ee8a6d98082f3b1e5429e32172280e7fc43fe184234f938ab396fc49940d3` |
