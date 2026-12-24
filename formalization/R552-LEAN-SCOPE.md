# R552: an absolute order cutoff for the Upper Matching Conjecture

The exact ranked statement in [ABSOLUTE.md](../results/graphs-and-algorithms/r552-upper-matching-catalan-range/ABSOLUTE.md) is [`KiwiLean.R552.upper_matching`](KiwiLean/R552/Absolute.lean).

- One absolute threshold works simultaneously for every positive regular degree, every order divisible by twice that degree, and every matching size up to half the order.
- Equality holds automatically for sizes zero through two, holds exactly for triangle-free graphs at size three, and identifies the block union for sizes at least four.
- The result is existential: it does not give a numerical cutoff, settle the small orders below it, or cover nondivisible orders.

## Replay

From `formalization/`, with its pinned Lean and Mathlib:

```sh
lake build +KiwiLean.R552.Absolute:olean
lake env lean -DwarningAsError=true --error=hasSorry KiwiLean/R552/Absolute.lean
```

The formalization uses only `propext`, `Classical.choice`, and `Quot.sound`.
