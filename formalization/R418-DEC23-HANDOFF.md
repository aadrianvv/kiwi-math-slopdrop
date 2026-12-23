# R418 Cameron: December 23 continuation

No complete theorem or badge. Source root `formalization/KiwiLean/R418/`.

## Strict, compiler exit 0

* `MarkedOrbitCount.lean` — `marked_set_count`: genuine action-orbit count, with at most `N^b (N choose l)` markings and no factorial penalty for the `l` markers. Repaired a missing explicit binder type `(g : G)` that formerly prevented elaboration.
* `ShufflePositions.lean` — `BlockShape.decomposition` and `BlockShape.card_mul_factorials`. Actual equivalence between a permutation of kn positions and an assignment to k labelled n-point blocks with independent internal orderings. `#shapes * (n!)^k = (kn)!` for all k,n including zero.
* `NormalizedOrbitBounds.lean` — pre-existing draft. Fresh strictly compiled `.olean` generated and diagnostics empty; the runner was edited while waiting and its shell process reported exit 2 **after** compiling. Obtain a fresh explicit successful receipt before public status changes.

## Drafts / replay queue (NOT yet claimed as passing)

1. `UnlabelledFrame.lean` (previous draft) → unlabelled global action-orbit injection from independent local placements; excludes D from the permutation test pads.
2. `LabelledFrame.lean` imports 1 and `ShufflePositions`. Global labelled action-orbit injection of triples (marker permutation, balanced position partition, word of local tuple types); no simultaneous group placement needed. Clears factorial denominator to avoid integer division.
3. `FrameBounds.lean` imports 2 and `NormalizedOrbitBounds`: both sharp §4 liminf estimates from actual one-slot frames for each k, at fixed permanent pad width (no global counting axiom).
4. `OrderWitness.lean` → adjacent-transposition order test uniformly for all increasing lists from a non-totally-indiscernible sequence. `OrderMarker.lean` applies it to reading actual marker order from the extreme pads, with two free middle slots.
5. `RobustCut.lean` → existence of a robust adjacent left-count test, and restoration from finite exterior deletion, from the explicit BL same-profile orbit invariant. `MovingMarker.lean` makes the test literally a comparison of individual markers: all same-side markers agree over every shared pad; the short cut witness proves cross-cut distinction even after naming more pads.
6. `ContactThinning.lean` → infinite no-cross-designation subset from bounded outdegree, by induction on outdegree: one infinite incoming fibre reduces the degree there; otherwise increase beyond the forbidden neighbours of a finite prefix. No count/degree bound is imposed on incoming edges.

Every check uses `source /tmp/kiwi-lean-dec22/env.sh`, compiler2 lock and `lean -j1 -DwarningAsError=true --error=hasSorry`. No bulk rebuilds. Compiles briefly paused for S0006 I/O priority, 00:25 UTC. The separate `r418-one.sh` can be used after resume. Run #print axioms on the final endpoints after all compiled.

## Remaining mathematics

The robust tests and counted global frames intentionally meet at a local-placement boundary, not a missing counting hypothesis. Construct a common pad width for the finite collection of representatives, source/target index lists and their transports by subgroup elements fixing D; integrate those with `MovingMarker`/`OrderMarker` to instantiate the frames. The original framework's external BL and BBH theorems (full monadic-NIP and monadic-stable reductions) remain absent, as do the end-to-end component quotient and labelled partition/unlabelled decoration assembly. The row stays unverified even if all above draft modules pass.

`TwoBank.lean` defines a simpler simultaneous local placement than the manuscript's representative-by-representative narrative. Since all representatives form a finite family, choose *two* long actual increasing index banks, one below all cuts and one above all cuts, avoiding all exceptions and data preimages. For a fixed gap i, source marker j is low-bank j for j≤i and high-bank j otherwise. A single automorphism per gap sends the resulting list to the all-low-marker target and fixes both extreme pads and D pointwise. This supplies every representative for that gap at once, not a simultaneous action on independently chosen gaps. `common_extreme_banks` and `bank_gap_placements` implement these precise steps (draft, uncompiled during hold). Remaining finite bookkeeping is to attach the individual tests, verify off-anchor and distinct orbit labels, and specialize to finite local-orbit representatives.
