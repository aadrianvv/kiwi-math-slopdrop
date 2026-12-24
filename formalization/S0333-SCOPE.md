# S0333 formalization scope

Status: ✅ full ranked closure. The complete statement in `integration/ranking.tsv` is proved, including the literal raw outward cut denominator over every nonempty subset omitting the sink, the `κ ≤ 6` square-root family, and an `Ω(N^η)` family for every real `η < 1` with positive constant and cut bound depending on `η`.

## Final ranked theorems

`KiwiLean/S0333/Closure.lean` defines `expectedAbsorption T K p s` as the finite-path expected first-hit age at horizon `T`, and `maxExpectedAbsorption T K p` as its finite supremum over **all** initial states. `hits_expectedAbsorption` proves that every positive-mass length-`T` path from every state hits the sink. Thus the capped-age definition is the genuine absorption expectation on every nonzero-probability path, not a weakened surrogate.

The final theorem `s0333_ranked_closure_all_eta` proves:

1. For every `K ≥ 3`, the explicit `p = 1/3` family has `κ ≤ 6` and
   ```text
   (1/16) √N ≤ maxExpectedAbsorption,
   ```
   where `N = |State (halfT K) K|`.
2. For every real `η < 1` and every `K ≥ 3`, there are `k ≥ 1` and `c > 0` such that the explicit family with `r = 2^k`, `p = 1/(r+1)` has
   ```text
   κ ≤ 2(r+1),   and   c N^η ≤ maxExpectedAbsorption.
   ```

For nonnegative `η`, the proof chooses `k` with `(k+1)η ≤ k` and uses `c = 1/(2r^3 2^η)`. For negative `η`, it uses `k = 1` and `c = 1`: `N ≥ 1` gives `N^η ≤ 1`, while `expectedAbsorption_layerZero` and `one_le_maxExpectedAbsorption` prove that the maximum is at least one. Therefore no nonnegative-exponent assumption is hidden in the final all-`η` theorem. `s0333_ranked_closure` also packages the nonnegative-exponent version with the explicit `generalC` constant.

## Construction and cut bound

`Chain.lean` defines the actual state `State T K = Option (Σ _ : Fin T, Word K)`, where `Word K = Σ k : Fin K, Fin k → Bool` is a binary word of length `k < K`. It proves exactly `2^K-1` words and `1+T(2^K-1)` states. `stepMass` implements the sink, forced layer-zero, leaf, and ordinary transitions; nonnegativity and total mass one are proved in every branch, and `stepPMF`/`stepKernel` package the genuine one-step kernel. Every positive-mass nonsink transition strictly decreases the countdown label.

`Flow.lean` proves the generic conservative-flow net-cut identity and raw-weight bound. `Routing.lean` constructs the explicit append-only flow, proves vertex weight at most two, exact outgoing and single-parent incoming formulas, unit net supply, and capacity `(2/p) * stepMass`. Consequently every nonempty sink-omitting cut has raw outward weight at least `(p/2)|A|`. `cutRatio` and `cutKappa` implement the literal ranked ratio and its supremum over all such subsets, proving `κ ≤ 2/p` and `κ ≤ 6` at `p = 1/3`.

## Absorption proof architecture

`FinPath.lean` defines indexed finite paths, product path mass, total mass one, hitting and hit-before events, exact successor recursions, and capped first-hit age. It proves `E[age] ≥ n(1-hitProb)` and the exact horizon identity

```text
E_(n+1) = E_n + 1 - H_n.
```

`RankChain.lean` defines the abstract rank kernel and proves the interior martingale identity `pρ^(k-1) + (1-p)ρ^(k+1) = ρ^k` for `ρ = p/(1-p)`. Horizon induction gives the excursion bound `≤ ρ^k`, ordinary-hit decomposition, and the iterated top bound `H_n(top) ≤ nρ^(K-1)`.

`Projection.lean` defines `stateRank = K - |w|` and proves the exact actual-to-rank weighted transition identity in all leaf, empty-word, and interior cases. `hitProb_state_le_rank` then compares actual and abstract hitting probabilities by dynamic-programming induction whenever `n < t.val + 1`. This avoids any unformalized infinite path space or strong Markov premise. `expectedHitAge_topRoot_succ_lower` derives the actual top-root bound `3(n+1)/4 ≤ E[age]` whenever `nρ^(K-1) ≤ 1/4`.

## Explicit families and unboundedness

`Family.lean` takes `n = 2^(K-3)` and `T = n+1` for `K ≥ 3`. It proves `n(1/2)^(K-1) = 1/4` and `N ≤ (2^K)^2`, yielding the `(1/16)√N` bound. `s0333_one_third_counterexample_family` joins it to `κ ≤ 6`; `s0333_one_third_max_family` lifts it to the maximum over all initial states. `halfN_le_card` and `exists_large_half_family` prove arbitrarily large state spaces.

`General.lean` takes `r = 2^k`, `p = 1/(r+1)`, `n = r^(K-3)`, and `T = n+1` for `k ≥ 1` and `K ≥ 3`. It proves `nρ^(K-1) ≤ 1/4`, `N ≤ 2(2r)^K`, and, under `(k+1)η ≤ k`,

```text
N^η ≤ 2^η r^K.
```

The explicit positive constant `generalC k η = 1/(2r^3 2^η)` then gives `generalC k η * N^η ≤ maxExpectedAbsorption`, with `κ ≤ 2(r+1)`. `exists_general_exponent` supplies such a `k` for every `0 ≤ η < 1`. `generalN_le_card` and `exists_large_general_family` prove arbitrarily large state spaces for each fixed `k`.

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0333.sh
```

The script builds the pinned dependencies, checks source hashes, and cold-compiles all ten modules—`Rank`, `FinPath`, `Chain`, `Flow`, `Routing`, `RankChain`, `Projection`, `Family`, `General`, and `Closure`—sequentially with `-DwarningAsError=true --error=hasSorry`. The final replay passed with 140 axiom reports. Every report is axiom-free or uses only `propext`, `Classical.choice`, and `Quot.sound`; `s0333_ranked_closure_all_eta` itself reports exactly those three standard axioms. The S0333 sources contain no `sorry`, `admit`, `native_decide`, or custom `axiom`.

## Outstanding ranked scope

None. The complete ranked statement and its claimed scope are closed. Alternative finite-horizon and dynamic-programming proofs are used where they simplify formalization; no informal strong Markov argument is assumed as a Lean premise.
