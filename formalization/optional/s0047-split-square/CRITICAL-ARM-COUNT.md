# S0047: critical-hook trace, shape count

These modules prove the bound on **actual self-conjugate Young subdiagrams**, not a numerical surrogate or just a count of formal labels. For a staircase of length (m) and area loss (r<m), the main endpoint `CriticalHook.exact_self_count` bounds their number by the finite arm budget from §6. The proof splits by the number of missing diagonal cells, proves the exact area identity, and injects each fiber into multisets of the prescribed (not merely bounded) size. The all-layers version supplies the independent uniform binomial bound in `short_self_count`.

This removes a shape-count premise from the flip-trace bound. The actual character-restriction/flip identity, the ordinary Specht-to-skew branching bridge, and the full signed occurrence statement are **not** claimed here. Neither the ranked row nor the exceptional hook is fully formally certified.

Strict replay, Lean 4.35.0 / Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; the public endpoints show only `propext`, `Classical.choice`, and `Quot.sound`. Tab-separated module, source SHA-256, compiled object SHA-256, and compiler time (s):

```text
KiwiLean.S0047.CriticalHookArms	d591c3731bd0361f2bce56886812fbcd60e93cc402dbfd75dc3637111b1cbc51	1fbde058dca966bec9ffb23993054c13f6c08d789fc9c64a1facc7d2e857d57c	4.669
KiwiLean.S0047.CriticalHookArmCount	40da59ed9e413310599c61c0bb686e95b494d1b0027fe7429f0b516ec67cade0	9d203d52686e5d9c20e21d893d2e1fbf4ae8ce903feb7bae37b3623ed2167403	3.429
KiwiLean.S0047.CriticalHookArmBudget	5787371a822c8769aec712dcbba7ded61b498c08b7d598a10a75cce3e7320ee4	410d1a2f3bf2de3c60ec282324d4b680c63f457af6a2e47c702962a02918c9ba	3.239
KiwiLean.S0047.CriticalHookExactCount	b082fcc82b9043f95f2d57747db8c612229cbc14b27a582d7908a8e29261651d	7e2ac1f8923d66f73d20a64ebf867aa7c37aa0c3816d178563cafb0f2ffe2725	3.224
```
