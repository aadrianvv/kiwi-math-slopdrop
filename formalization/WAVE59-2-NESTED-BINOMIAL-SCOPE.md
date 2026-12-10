# Wave 59.2: unshifted nested-binomial log-concavity

[MathOverflow 468413](https://mathoverflow.net/q/468413) asks about the
coefficients of the two-level binomial in the binomial basis.
[`nested_binomial_coefficients`](KiwiLean/Wave59_2.lean) gives both the
finite evaluation identity that identifies those coefficients and log-concavity
without internal zeros, for every positive edge size and edge count.
[`chooseEval_injective`](KiwiLean/Wave59_2Core.lean) checks uniqueness of
the basis representation. No finite computation or unproved coefficient
recurrence is assumed.

The same files check the exact support criterion `coeffZ_support`,
binomial-normalized log-concavity `normalizedCoeff_logConcave`, and the
strict inequality whenever both adjacent coefficients are positive
(`coeffZ_strict_at`). This does not claim the shifted or multilevel results.

Replay from any working directory:
`bash formalization/replays/check-wave59-2-nested-binomial.sh`.
All printed theorems use only Lean's standard axioms.
