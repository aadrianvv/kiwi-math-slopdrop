# Wave 11.F scope: Feigenbaum spectral limit and Perron asymptotics

Status: ✅ `KiwiLean.Wave11F.wave11_f_ranked_closure` proves the complete ranked statement and passes the strict 24-module cold replay with 40 allowed-axiom reports.

## Ranked statement and Lean semantics

The closure packages five results for the actual recursive Feigenbaum adjacency matrices:

- There is a continuous, monotone limiting function `H : ℝ → ℝ` with limits zero at `atBot` and one at `atTop`, and for every `n` and `t`, `|H t - cdf n t| ≤ 5 * (1/2)^n`. Here `cdf n` is the empirical CDF of the actual adjacency eigenvalues, including multiplicity.
- Every adjacency characteristic-polynomial root has multiplicity at most two. The stronger simple-spectrum theorem is the separate Audit 2.5 development.
- For every `n ≥ 1`, the actual spectral radius `feigRadius n` satisfies the source's conjectured bound
  `feigRadius n ≤ ((4/3) * n * (n+1) * (n+2)) ^ (1/3)`.
- For every `n ≥ 34`, `|feigRadius n - (2√n + 2)| ≤ 26004/√n`, giving the ranked `2√n + 2 + O(n^(-1/2))` asymptotic with an explicit eventual constant.
- `feigRadius n / √n → 2`.

`feigRadius` is defined as the maximum absolute eigenvalue of the actual Hermitian adjacency matrix and is proved equal to its top eigenvalue. The CDF, interlacing, Perron, and error arguments are local Lean proofs. The small rational pivot certificate uses `decide +kernel`; the older external Python replay is not a premise.

## Ranked boundary

This proves the empirical-CDF limit and the companion Perron asymptotics/bound described in the ranked row. It does not claim the separate simple-spectrum result as new, other Feigenbaum graph parameters, or the source's spanning-tree conjecture.

## Verification

From `formalization/` run:

```bash
./replays/check-wave11-f-cold.sh
```

The replay checks all 24 source hashes and rebuilds every local module from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 40 reports use only `propext`, `Classical.choice`, and `Quot.sound`; the script rejects `sorry`, `admit`, `native_decide`, and custom axioms.
