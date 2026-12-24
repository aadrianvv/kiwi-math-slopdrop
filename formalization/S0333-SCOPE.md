# S0333 formalization scope

Status: 🟡 verified explicit finite-chain semantics, finite-horizon path probabilities, the abstract rank kernel, algebraic excursion estimate, and the complete raw-cut/`κ` bound including `κ ≤ 6`; abstract and actual hitting bounds, the actual absorption-expectation lower bound, and the explicit `p = 1/3` `Ω(√N)` family with `κ ≤ 6` are proved; the general `Ω(n^η)` family remains open.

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

### Finite-horizon paths and the abstract rank kernel

`KiwiLean/S0333/FinPath.lean` defines indexed finite paths `FinPath V x n`, with exactly `n` transitions and recursive `Fintype` and `DecidableEq` instances. Path mass is the product of one-step masses. For a nonnegative kernel with row sums one, `sum_mass` proves that all length-`n` path masses sum to one. The recursive predicates `Hits` and `HitBefore` define finite-horizon hitting events; `eventProb`, `hitProb`, and `hitBeforeProb` sum their path masses. The module proves nonnegativity, the upper bound one, exact zero- and one-step recursion formulas, and monotonicity of `hitProb` in the horizon. These are finite-path statements and do not yet invoke an infinite path space or a strong Markov theorem.

`KiwiLean/S0333/RankChain.lean` defines the abstract rank state `Fin (K+1)` and its zero-absorbing, top-hold/down, and interior down/up kernel `rankStep`. It proves nonnegativity, total mass one, and the exact weighted-sum formulas at zero, at the top, and in the interior. This kernel is not yet coupled to the actual countdown chain.

For `ρ = p/(1-p)`, `rank_martingale_identity` proves the interior identity `pρ^(k-1) + (1-p)ρ^(k+1) = ρ^k`. Horizon induction then proves `hitBeforeProb_rank_le`: the abstract probability of hitting rank zero before rank `K`, starting at `k`, is at most `ρ^k` in every finite horizon. `hitProb_rank_le_hitBefore_add_top` decomposes ordinary hitting into an excursion term plus hitting from the top. The resulting top recurrence is iterated by `hitProb_rankTop_le_mul` and `hitProb_rankTop_le_mul_power`, yielding `hitProb rankStep zero (rankTop K) n ≤ nρ^(K-1)` for `0 ≤ p ≤ 1`. These are complete finite-horizon theorems for the abstract rank kernel only; they are not yet theorems about the actual countdown state.

`FinPath.firstHitAge` defines the first hitting index, capped at the path horizon when there is no hit. It proves the age is at most the horizon and equals the horizon on every miss. `expectedHitAge_lower` then proves the generic expectation bound `n(1-hitProb) ≤ expectedHitAge`, with `expectedHitAge_lower_of_hitProb_le_quarter` giving `3n/4` when the hit probability is at most `1/4`. `expectedHitAge_rankTop_lower` specializes this to the abstract top rank under `nρ^(K-1) ≤ 1/4`. No actual-chain expectation is inferred without the outstanding bit-level coupling and countdown censoring proof.

`KiwiLean/S0333/Chain.lean` now defines the actual finite state `State T K = Option (Σ _ : Fin T, Word K)`, where `Word K = Σ k : Fin K, Fin k → Bool` is a binary word of length `k < K`. It defines the empty word, dependent append and erase operations, and the countdown predecessor. `card_Word` proves exactly `2^K-1` words by the finite geometric sum, and `card_State` proves exactly `1+T(2^K-1)` states.

`stepMass` implements the manuscript’s sink, layer-one, leaf, and ordinary transitions: layer one goes to the sink with mass one; a leaf goes to the sink with mass `p` and erases with mass `1-p`; an ordinary state appends either fair bit with mass `p/2` each and erases with mass `1-p`, always decreasing the countdown. `stepMass_nonneg` and `stepMass_total` prove nonnegativity and total mass one in every branch. `stepPMF` packages these masses as a genuine `PMF`, with `stepPMF_apply_toReal` recovering the real masses and `stepKernel` giving the actual one-step kernel. `stateLabel_lt_of_stepMass_pos` proves that every positive-mass nonsink transition strictly decreases the countdown label, including a same-word hold.

### Generic conservative-flow raw-cut bound

`KiwiLean/S0333/Flow.lean` defines `outwardWeight`, `inwardWeight`, and `internalWeight` for an arbitrary finite vertex type and real edge weights. Complement splitting and `Finset.sum_comm` prove the exact identity

```text
∑ i ∈ A, ((∑ j, f i j) - ∑ j, f j i) = outwardWeight f A - inwardWeight f A.
```

Thus unit net supply at every vertex of `A` gives `card A = outwardWeight f A - inwardWeight f A`. Nonnegative incoming flow makes the net outward flow at most the gross outward flow. If every outward edge also satisfies `f i j ≤ c * p i j`, summation proves `outwardWeight f A ≤ c * outwardWeight p A`. The final theorems `card_le_mul_rawOutwardWeight` and `div_card_le_rawOutwardWeight` therefore conclude

```text
card A ≤ c * raw outward transition weight,   and   card A / c ≤ raw outward transition weight (c > 0).
```

This generic theorem isolates the nonnegativity, unit-supply, and edge-capacity obligations used by the explicit construction.

### Explicit append-only flow and the complete cut bound

`KiwiLean/S0333/Routing.lean` defines the total auxiliary weight `auxVertexFlow T K t w` through a word state by recursion on `T − t`. It proves `0 ≤ auxVertexFlow ≤ 2` and the exact recurrence `V = 1 + incoming`. New dependent-word lemmas prove `erase (append w b) = w`, reconstruction of a nonempty word from its erased prefix and last bit, and injectivity of append. Countdown-successor lemmas identify the unique parent layer.

The edge function `routingFlow` sends layer-one and leaf flow directly to the sink and splits ordinary append flow equally between the false and true children. `sum_routingFlow_source` proves outgoing total `V`; `sum_routingFlow_target` proves that incoming flow is exactly the single parent contribution `V(parent)/2` when a parent exists and zero otherwise. Their difference is one at every nonsink state, proving `routingFlow_unitSupply`. The capacity theorem `routingFlow_le_capacity` proves `routingFlow i j ≤ (2/p) * stepMass p i j` in every branch.

Consequently `rawOutwardWeight_lower` proves, for every `A` omitting the sink,

```text
(A.card : ℝ) * (p / 2) ≤ outwardWeight (stepMass p) A.
```

`cutRatio` implements the literal raw-cut ratio and `cutKappa` its supremum over all nonempty sink-omitting subsets. `cutRatio_le_two_div` and `cutKappa_le_two_div` prove `κ ≤ 2/p`; `cutKappa_le_six` specializes this to `κ ≤ 6` at `p = 1/3`. This completes the cut half of the ranked counterexample, but says nothing yet about expected absorption time.

### Actual rank projection before countdown expiry

`KiwiLean/S0333/Projection.lean` defines `stateRank`, sending the sink to rank zero and a word state to `K - |w|`. It proves the exact append/erase rank formulas and the weighted projection identity `sum_stepMass_stateRank`: at every non-forced layer, the actual transition sum of any rank-dependent function equals the abstract `rankStep` sum. Leaf, empty-word, and interior cases are all included. An exact successor-layer theorem identifies every positive-mass nonsink transition with the countdown predecessor.

`hitProb_state_le_rank` then proves by horizon induction that the actual sink-hitting probability is at most the abstract rank-zero hitting probability whenever `n < t.val + 1`. Zero-mass successors are discharged trivially and positive-mass successors use the exact layer formula. This is a direct dynamic-programming comparison, not an asserted pathwise coupling. It applies only before the forced layer-zero transition.

`topRoot` packages the manuscript’s initial state `(T, ∅)`. `hitProb_topRoot_le_mul_power` specializes the comparison and abstract top bound to `Hₙ ≤ nρ^(K-1)` for `n < T`. The generic capped-age identity `expectedHitAge_succ_eq` proves `Eₙ₊₁ = Eₙ + 1 - Hₙ`. Combined with the earlier expectation lower bound, `expectedHitAge_topRoot_succ_lower` proves the actual top-root bound `3(n+1)/4 ≤ E[age]` whenever `nρ^(K-1) ≤ 1/4`. Finally, `hits_topRoot_of_mass_pos` proves that every positive-mass length-`T` path from the top root hits the sink, so this is the genuine absorption expectation on every nonzero-probability path, not merely a capped surrogate. Explicit parameter choices and the `Ω(√n)` and `Ω(n^η)` asymptotic families remain open.

### Explicit `p = 1/3` square-root family

`KiwiLean/S0333/Family.lean` takes `n = 2^(K-3)` and `T = n+1` for `K ≥ 3`. It proves `n(1/2)^(K-1) = 1/4`, so the actual expectation theorem applies. Writing `N = |State T K|`, elementary power estimates give `sqrt N ≤ 2^K` and hence `s0333_one_third_sqrt_family` proves `(1/16)sqrt N ≤ E[age]`. `s0333_one_third_counterexample_family` joins this to `cutKappa_le_six`, giving `κ ≤ 6`. `halfN_le_card` and `exists_large_half_family` prove that these state spaces are arbitrarily large. The general fixed-`p` exponent and every-`η < 1` asymptotic package are not yet formalized.

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0333.sh
```

The script builds the pinned dependencies, checks source hashes, compiles `Rank.lean`, `FinPath.lean`, `Chain.lean`, `Flow.lean`, `Routing.lean`, `RankChain.lean`, `Projection.lean`, and `Family.lean` from an empty local olean directory with `-DwarningAsError=true --error=hasSorry`, and prints 111 axiom reports. The final cold replay passed, and every report contains only `propext`, `Classical.choice`, and `Quot.sound` (with some computational lemmas using only a subset).

## Outstanding ranked scope

The general fixed-`p` exponent and every-`η < 1` asymptotic packaging, the `Ω(√n)` family with `κ ≤ 6`, and the general `Ω(n^η)` family for every `η < 1` remain unformalized. The checked state/kernel semantics, label decrease, explicit append flow, and complete cut bound are not claimed as an absorption closure.
