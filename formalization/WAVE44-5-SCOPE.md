# Wave 44.5 scope: transcendence of unbordered-word limits

Status: ✅ `KiwiLean.Wave44_5.wave44_5_ranked_closure` proves the complete ranked statement and passes the strict 18-module cold replay with 49 allowed-axiom reports.

## Ranked statement and Lean semantics

For every `q ≥ 2`, the closure packages:

- `Transcendental ℚ ((1 - ∑' i, borderMass q i : ℝ) : ℂ)`, the actual limiting unbordered-word probability;
- transcendence of `fullExtension q a` at every nonzero algebraic `a` with `‖a‖ < 1` outside the actual dyadic pole predicate;
- `MeromorphicOn (fullExtension q) {a | ‖a‖ < 1}`;
- the exact simple-pole iff `SimplePole (fullExtension q) a ↔ dyadicPole q a` throughout the open unit disk, with analyticity at every non-pole;
- the unit-circle natural-boundary statement, excluding every meromorphic extension across any boundary point that agrees with `fullExtension q` on the inside of a ball;
- non-D-finiteness of the actual `wordSeries q`: for every order `d` and polynomial coefficients `p` with `p d ≠ 0`, the corresponding iterated-derivative equation cannot hold on a neighborhood of zero.

`borderMass`, `wordSeries`, and `fullExtension` are the local definitions derived from actual unbordered-word counts and the functional equation. The direct specialization proof uses the concrete affine recurrence and auxiliary-polynomial argument; it does not assume Nishioka specialization as an external premise. The older Nishioka-based declarations remain companions, not dependencies of the ranked closure.

## Ranked boundary

This answers the rationality/algebraicity clause of MathOverflow 252088 Q2 for every `q ≥ 2` and proves the companion pole, natural-boundary, and non-D-finiteness obstructions. It does not rule out every informal “nice formula” in Q1 or classify all values at poles.

## Verification

From `formalization/` run:

```bash
./replays/check-wave44-5-cold.sh
```

The replay checks all 18 source hashes and rebuilds every local module from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 49 reports use only `propext`, `Classical.choice`, and `Quot.sound`; nested Lean comments are removed before the script rejects `sorry`, `admit`, `native_decide`, and custom axioms. No external mathematical premise or computation is used.
