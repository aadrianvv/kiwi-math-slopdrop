# Lean replay: Speyer’s quadratic coefficient (P2a)

[The full Lean theorem](../../formalization/KiwiLean/SpeyerP2aFull.lean)
proves both assertions of [the ranked result](proofs/quadratic.md):

- The coefficient of degree two is nonnegative for every finite matroid.
- For connected matroids, that coefficient is monotone under passage from a
  connected minor to its ambient matroid, with minor ground size at least two.

The theorem uses Mathlib matroids. Its `actualG` is defined by the
[Fink–Speyer basis-cone Laurent formula](https://arxiv.org/html/1004.2403#S8)
(equation 15), normalized to the g-polynomial. In the literature, Fink and
Speyer identify this formula with the K-theoretic definition. This replay
starts from the basis-cone formula; it does not formalize equivariant
K-theory or that published equivalence.

The replay checks the basis-cone computation and its quadratic coefficient
extraction, marked deletion–contraction, the mixed-term sign via shifted
chamber sums and local block weights, the component and series/parallel
reductions, and the connected-minor chain. The earlier conditional
[entry point](../../formalization/KiwiLean/SpeyerP2a.lean) remains available
for reference. No positivity, displacement, or structural interface is an
assumption of the full theorem. It does not cover the quartic or assert
positivity of every coefficient.

## Reproduce

From the repository root, with the pinned Lean and mathlib environment:

```sh
bash formalization/replays/check-speyer-p2a-cold.sh
```

The theorem is `KiwiLean.Speyer.Structure.speyer_p2a_quadratic`. The strict replay checks all 191 source hashes and rebuilds the complete local import closure from an empty local olean directory with warnings as errors and `--error=hasSorry`. All 285 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. The scan rejects `sorry`, `admit`, `native_decide`, and custom axioms throughout the closure. See the [full ranked scope](../../formalization/P2A-SCOPE.md).
