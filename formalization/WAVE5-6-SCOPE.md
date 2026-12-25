# Wave 5.6 scope: consecutive-pattern avoidance reciprocals are not entire

Status: ✅ `KiwiLean.Wave5_6.FullFamily.wave5_6_ranked_closure` proves the complete ranked negative answer and infinite families and passes the strict seven-module cold replay with 39 allowed-axiom reports.

## Ranked statement and Lean semantics

The closure packages:

- an actual `σ : Perm 6` satisfying `(σ i).val + 1 = pattern i.val` for every `i`, hence the literal pattern 254163;
- `(complexSeries ((avoidanceEGF (σ:=σ))⁻¹)).radius ≤ 8`;
- for every `f : ℂ → ℂ` agreeing near zero with the reciprocal of the actual avoidance-EGF sum, `¬ Differentiable ℂ f`;
- `HasCounterexample m` for every even `m ≥ 6`;
- `HasCounterexample m` for every `m ≥ 2` outside the two explicit sparse sequences `1+2^s` and `1+3*2^s`.

`avoidanceEGF` is formed from the actual consecutive-pattern avoidance counts. `HasCounterexample m` supplies an actual `Perm m` and proves that no entire function can have the reciprocal avoidance germ. Thus this is a direct non-entireness theorem, not merely a finite-radius estimate or a conditional pole statement.

The proof uses the local cluster identity, overlap-parity sign coherence, periodic marked-window growth, and the coefficient-summability obstruction for an entire function. It needs no external continuation theorem or computation. The separate meromorphic-continuation and negative-pole development remains a stronger companion documented in `WAVE5-6-POLE-SCOPE.md`; it is not a premise of this closure.

## Ranked boundary

This answers the pure `u=0` Elizalde–Noy question negatively and covers every even length from six plus the stated density-one family. It does not classify the remaining sparse lengths, all patterns, weighted occurrences, or every pole.

## Verification

From `formalization/` run:

```bash
./replays/check-wave5-6-cold.sh
```

The replay checks all seven source hashes and rebuilds every local module from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 39 reports use only `propext`, `Classical.choice`, and `Quot.sound`; nested Lean comments are removed before the script rejects `sorry`, `admit`, `native_decide`, and custom axioms. External Python checks are sanity-only.
