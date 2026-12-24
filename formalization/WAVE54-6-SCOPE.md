# Wave 54.6 scope: exposed red moves in the convex-grabbing game

Status: ✅ `KiwiLean.Wave54_6.wave54_6_general_ranked_closure` and `KiwiLean.Wave54_6.wave54_6_ranked_closure` prove the complete ranked statement and pass the strict two-module cold replay with 10 allowed-axiom reports.

## Ranked statement and Lean semantics

The ranked row asks for the two equivalent greedy conjectures for the convex-grabbing game, together with the weighted minimax inequality and the loss bound for other moves. The formalization uses an arbitrary real normed additive commutative group `E`, an arbitrary finite position `s : Finset E`, and an arbitrary Boolean coloring `red : E → Bool`. Legal moves are actual extreme points of `convexHull ℝ (↑s : Set E)`; this includes collinear and otherwise degenerate finite positions and is not restricted to points in general position.

`Wave54_6.lean` defines the finite recursive minimax value and proves that it satisfies the actual legal-move membership, lower-bound, and attainment fields of `IsValue`. Exposure persistence is proved from monotonicity of convex hulls and extreme points, and every nonempty finite position has an exposed point by compactness of its convex hull. No general-position, dimension-two, or external-game premise is added.

`Wave54_6Closure.lean` defines `binaryWeight red v = if red v then 1 else 0`. The final `wave54_6_ranked_closure` proves all four binary forms:

- **Greedy-move:** if an exposed red point exists, some exposed red point attains the score-difference minimax recurrence.
- **Strong greedy-move:** every exposed red point attains that recurrence.
- The same existence statement for the next player's own-reward value.
- The same universal statement for own reward.

The own-reward value is `(convexValue w s + ∑ v ∈ s, w v) / 2`. Its move equation is exactly `w u + ∑ v ∈ s.erase u, w v - ownRewardValue w (s.erase u)`, so the binary theorems concern the players' actual rewards, not only an auxiliary score difference.

## General weighted minimax scope

For an arbitrary type with decidable equality, arbitrary persistent legal removals, arbitrary real rewards bounded by `M`, and any `IsValue` function `F`, `wave54_6_general_ranked_closure` packages:

```text
w u ≤ F s + F (s.erase u) ≤ 2 * M - w u
0 ≤ F s - (w u - F (s.erase u)) ≤ 2 * (M - w u)
F s = w u - F (s.erase u)  when w u = M.
```

Thus every legal move has the stated two-sided loss bound, and every legal move of globally maximal allowed reward is optimal. The existing `exposed_maximum_reward_optimal` and `exposed_maximum_own_reward_optimal` theorems instantiate this arbitrary-real-weight result to the convex game.

## Ranked boundary

The separate no-reveal conjecture and asymptotic extremal-score question are outside this ranked row and are not claimed. The optional Python sanity search is not a premise. The proof is entirely symbolic and uses no external computation.

## Verification

From `formalization/` run:

```bash
./replays/check-wave54-6.sh
```

The replay checks source hashes and rebuilds `Wave54_6.lean` and `Wave54_6Closure.lean` sequentially from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. It requires all 10 named axiom reports, rejects `sorry`, `admit`, `native_decide`, and custom axioms, and confirms that every report uses only `propext`, `Classical.choice`, and `Quot.sound`. No ranked obligation remains.
