# S0047: critical hook and finite bases (2026-12-24)

Status: **partial; no rank badge.** Parent: `3ac5df87358c7d2867e1dacbd7186b2701369fd6`. The actual ordinary-staircase induction from the two finite bases was previously checked; the bases, critical-hook character estimates and enlarged staircase family are not claimed here.

## New kernel-verified modules

- `CriticalHookCorners` (Lean 4.35.0, strict, 3.56 s, only the three standard axioms): if a subdiagram has lost r cells, at least m−r original corners remain. A cell of the deleted shape is isolated iff it is an original staircase corner that can be restored. Removing a retained original corner creates exactly one new isolated skew cell and preserves the others. These are assertions about the concrete Young diagrams, not an abstract assumed graph.
- `CriticalHookArithmetic` (strict, 3.82 s): computes the involution/arm upper bound on the whole 8≤m≤27 range, proves the uniform integer fourth-power comparison for m≥28, and derives the factorial lower bound from the branching recurrence. The final strict arithmetic lemma forces both signed multiplicities positive *if* the genuine degree lower bound and flip trace estimates have been established. It does not assert those inputs. Printed axiom sets are subsets of propext, Classical.choice and Quot.sound.
- `CyclicNumericCore` (strict, 2.53 s): a reflected checker for an explicitly split interval of row shapes. This is only the numerical layer.

## Reproducible, not yet fully replayed

The source producer at `formalization/optional/s0047-split-square/finite-cyclic-bases/emit-signed-replay.py` reads the frozen neighboring JSON, without fetching or trusting any supplier. It produces named proof terms for 3,327 predecessor nodes, a signed rule layer, and separate numerical and support proofs for the two decision trees. The number of all partitions of 36 and 45 is 107,111; after requiring at least three rows and width at least two, and excluding one critical hook in each base, there are **107,065 regular targets**. Reproducible numerical computations are not themselves a proof of signed occurrence.

For a fresh workspace, restore the pinned OAI Saxl slice as at the parent, overlay `formalization/optional/s0047-split-square/development/dec24/overlay/*.lean` into `formalization/KiwiLean/S0047/`, and run the producer with `--output formalization/KiwiLean/S0047`. Check first `BaseGeo8Join008` and `BaseGeo9Join031` (pure geometry), then `CyclicBaseSeeds`, `CyclicBaseTree`, `BaseCover8Closed`, `BaseCover9Closed` and finally `BaseCoverAllRegular`. The two actual cover closures are not certified by this checkpoint. The overlay is reviewable work-in-progress, kept separate so earlier strict sources are not overwritten. Use `--error=hasSorry -DwarningAsError=true`; no native-decide axiom is used.
