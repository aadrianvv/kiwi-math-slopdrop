# Native R404 dyadic shell bounds (partial verification)

The existing R398 outer-face theorem replaces the optional alternative Schoenflies-based finite graph proof in `Dec24UniformDyadicFisher.lean`. The exact theorem `KiwiLean.R404.Triangular.uniform_actual_dyadic_of_ordinary` passed a strict Lean 4.35.0 replay of all 115 local dependencies; only `propext`, `Classical.choice`, and `Quot.sound` occur. Source SHA256: `dedf54c1d1f1ddffd061cab30b4b80d1f413b88095e77927b0e04d08f5a0f02e`.

The bounds concern actual finite and terminal shell events. Uniform ordinary Fisher inputs and the crosscut premise remain explicit in this theorem, and the complete ranked near-critical profile is not yet verified. The optional donor topology proofs are independent alternatives, not credited as new results.
