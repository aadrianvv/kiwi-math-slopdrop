# Ordinary critical strip RSW: resource-bounded implementation

The public declaration `KiwiLean.R398.Arm.critical_stripRSW` has exactly its previous type. The original source SHA-256 on work-lean 514ca2d7a8be946620710434503a9a5959f55428 is `33177572b697c7ba18557d647b8a0b7679f309755204218abdfac46f0fc1111f`. The same finite mirror amplification, rectangle concatenation and small-box construction are split into five proof modules; the all-open small-box argument is generalized over its finite index set to avoid large numerals under elaboration. The former public imports remain visible. This is a compilation improvement for an existing theorem, **not new percolation mathematics**.

Isolated source and native-object prefix, 4 GB compiler ceiling, pinned Lean 4.35.0/mathlib 56a00585. `Dec25StripChecks` imports all five proof objects directly and audits their twelve claims (standard axioms only); the original public declaration passed separately in 3.46 s. Its original consumer `RSWNoInputComplete` also passed in the rebuilt prefix. The remaining analytic consumers are tracked separately and are not claimed here.

|Module|Source SHA-256|Native object SHA-256|
|---|---|---|
| Dec25StripMove | `578158eb70fbb2a1469d1d9e835fa3ba9803dd59a7a970cf6c8749927e4941a4` | `64ab9abf7de7152e25a3876e34c8a58a02644887b6d652d11e173b9f4b36ac28` |
| Dec25StripOrient | `d9049943bf855455bc9400f35cccc39a804c8bc90ac75a751ac6550e8323d0f1` | `0a1b18d54a5464d7ad50beed183a45564945ed47f4e239ff01504f56a030601d` |
| Dec25StripStitch | `211fc599556b46d1a3c52b92806747228335f4c3dcc4a46bde06dfeffc46009b` | `03d627d5dfde17d49ad3c77bdf027b205384da0c28925119f659d28e81264f31` |
| Dec25StripBounds | `cecd959c200444fa226e55eb5bb9d286467fce4a7f62c1cadc1af465c423677b` | `e994b5f2fc432bb7a3c33b5fd55de402f95fda0d42a0fa6143ac9e2575b6610a` |
| Dec25StripCriterion | `48c32a0ae39ac0872caaa3c3ec913341cbf76dc551aa4981fbddf1abd192e124` | `ffa102f8fa67c4fbaf33449565247639b81a34ff6e82e554e6668ad445f8f1ed` |
| Dec25StripChecks | `93fa0b29ac43b3b36889d8c48f47e18a8300d41619e5fd30b07d95314210498d` | `0a711523eb8437caf43cab41600c98ab85784e49a07b29755c223ae3f4178098` |
| StripRSWUnconditional | `a1a2f6b51997f9cbebd8930cd22d5d63ed7ef534ceecb0ef2cc76095ff24c906` | `7293089c06081333ebf22dd3100dc2847d227f196d59d9a3bdceeaadd50de489` |
