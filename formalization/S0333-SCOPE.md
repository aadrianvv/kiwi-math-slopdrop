# S0333 formalization scope

Status: 🟡 verified explicit finite-chain semantics and algebraic excursion estimate; no cut, absorption, or asymptotic closure is claimed.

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

These are exact algebraic lemmas only. They do not define a hitting time or a strong Markov property.

`KiwiLean/S0333/Chain.lean` now defines the actual finite state `State T K = Option (Σ _ : Fin T, Word K)`, where `Word K = Σ k : Fin K, Fin k → Bool` is a binary word of length `k < K`. It defines the empty word, dependent append and erase operations, and the countdown predecessor. `card_Word` proves exactly `2^K-1` words by the finite geometric sum, and `card_State` proves exactly `1+T(2^K-1)` states.

`stepMass` implements the manuscript’s sink, layer-one, leaf, and ordinary transitions: layer one goes to the sink with mass one; a leaf goes to the sink with mass `p` and erases with mass `1-p`; an ordinary state appends either fair bit with mass `p/2` each and erases with mass `1-p`, always decreasing the countdown. `stepMass_nonneg` and `stepMass_total` prove nonnegativity and total mass one in every branch. `stepPMF` packages these masses as a genuine `PMF`, with `stepPMF_apply_toReal` recovering the real masses and `stepKernel` giving the actual one-step kernel. `stateLabel_lt_of_stepMass_pos` proves that every positive-mass nonsink transition strictly decreases the countdown label, including a same-word hold.

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0333.sh
```

The script builds the pinned dependencies, checks source hashes, compiles `Rank.lean` and `Chain.lean` from an empty local olean directory with `-DwarningAsError=true --error=hasSorry`, and prints 14 axiom reports. The final cold replay passed, and every report contains only `propext`, `Classical.choice`, and `Quot.sound` (with some computational lemmas using only a subset).

## Outstanding ranked scope

The auxiliary append-only flow through every vertex, the raw outward-weight bound for every cut omitting the sink, the actual gambler’s-ruin hitting probability and strong Markov excursion argument, expected absorption lower bounds, `κ ≤ 6` with the `Ω(√n)` family, and the general `Ω(n^η)` family for every `η < 1` all remain unformalized. The checked state/kernel semantics and label decrease are not claimed as an absorption closure.
