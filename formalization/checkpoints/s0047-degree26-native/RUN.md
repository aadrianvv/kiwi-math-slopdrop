# S0047: degree 26, finite certificate audit

The prescribed self-conjugate shape is `[7,6,4,4,2,2,1]`. This checkpoint does **not** close degree 26 or the full ranked statement.

At source commit `53bbc4553b900fb20db009d9fdcb1aa7691473f6`, run:

```sh
python3 formalization/checkpoints/s0047-degree26-native/verify_spectral_inputs.py formalization
```

The script enumerates all 2,436 partitions of 26, recomputes all 610 nonzero source characters by signed rim-hook removal, checks their exact Plancherel norm, recomputes the symmetric and exterior square energies using the class of **the squared permutation**, and checks both truncated-correlation bounds for each of the 1,110 targets outside the six-row, tall, and strip-donor reductions. The full check uses 6,585 distinct requested character values. Invalid source values, energies, or insufficient prefixes fail an assertion. Run without Python's assertion-disabling optimization.

The independent Lean result `KiwiLean.S0047.FiniteMemoReplay.sound` shows why a sparse table may be replayed locally: every successful entry is checked against the exact recurrence on the shorter cycle tail; every miss evaluates the original recurrence. It does not assume the numeric table is correct. The theorem passed Lean 4.35.0 with `-DwarningAsError=true --error=hasSorry`; its axioms are `propext` and `Quot.sound`.

The proof of the actual Specht endpoint must still pass Lean before this degree is counted.
