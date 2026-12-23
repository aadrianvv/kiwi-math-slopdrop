# S0333 formalization scope

Status: 🟡 verified algebraic excursion estimate only; no Markov-chain or absorption closure is claimed.

## Checked statements

`KiwiLean/S0333/Rank.lean` defines the algebraic factor

```text
rankExcursionSuccess K ρ = (ρ^(K-1) - ρ^K) / (1 - ρ^K).
```

For `1 ≤ K` and `0 < ρ < 1`, `rankExcursionSuccess_eq_geometric` proves

```text
rankExcursionSuccess K ρ = ρ^(K-1) / (∑ i ∈ range K, ρ^i).
```

The proof uses the finite geometric-sum identity in the denominator-positive form `(1-ρ^K)/(1-ρ)`. Since every term is positive and the zeroth term is one, `rankExcursionSuccess_le` proves `rankExcursionSuccess K ρ ≤ ρ^(K-1)`. `rankExcursionSuccess_one_half_le` specializes this to `ρ = 1/2`, the ratio used by the manuscript’s `p = 1/3` example.

These are exact algebraic lemmas only. They do not define the downward chain, its transition probabilities, a hitting time, or a strong Markov property.

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0333.sh
```

The script builds the pinned dependencies, checks source hashes, compiles `Rank.lean` from an empty local olean directory with `-DwarningAsError=true --error=hasSorry`, and prints three axiom reports. Every report contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Outstanding ranked scope

The explicit binary-word/countdown chain and its downward transition semantics, the auxiliary append-only flow through every vertex, the raw outward-weight bound for every cut omitting the sink, the actual gambler’s-ruin hitting probability and strong Markov excursion argument, expected absorption lower bounds, `κ ≤ 6` with the `Ω(√n)` family, and the general `Ω(n^η)` family for every `η < 1` all remain unformalized.
