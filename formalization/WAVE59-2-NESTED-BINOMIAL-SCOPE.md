# Wave 59.2: unshifted nested-binomial log-concavity

Status: ✅ `KiwiLean.Wave59_2.wave59_2_ranked_closure` proves the complete ranked statement and passes the strict three-module cold replay with 24 allowed-axiom reports.

## Ranked statement and Lean semantics

[MathOverflow 468413](https://mathoverflow.net/q/468413) asks whether the coefficients `A_{t,d,k}` defined by

```text
choose (choose n t) d = ∑ k, choose n k * A_{t,d,k}
```

are log-concave for every positive `t` and `d`. The closure proves all of the following for the actual recursively defined `nestedCoeff t d`:

- the finite evaluation identity at every natural `n`;
- uniqueness of every rational binomial-basis representation, using `chooseEval_injective`;
- an integer witness for every coefficient, using triangular inversion at `n = k` and strong induction on `k`;
- `LogConcave (coeffZ t d)` on the zero-extended bilateral sequence.

`LogConcave` is not just a finite or adjacent-sample check: its fields require nonnegativity everywhere, positivity at every intermediate index between two positive endpoints, and `a (i-1) * a (i+1) ≤ a i ^ 2` for every integer `i`. Thus the ranked log-concavity and no-internal-zeros claims are both covered. The new integrality theorem closes the rational-versus-integer scope gap in the older development; no integrality premise is assumed.

The same files also check the exact support criterion `coeffZ_support`, binomial-normalized log-concavity `normalizedCoeff_logConcave`, and strict interior inequalities `coeffZ_strict_at`. These are companions, not additional hypotheses of the closure.

## Ranked boundary

This closes the unshifted two-level question only. Shifted palindromicity/log-concavity, even-parameter real-rootedness, and arbitrary multilevel extensions are separate rows and are not claimed. The proof uses local total-positivity, Toeplitz/convolution, recurrence, and support arguments; no published log-concavity theorem or external computation is a premise.

## Verification

From `formalization/` run:

```bash
./replays/check-wave59-2-nested-binomial.sh
```

The replay checks source hashes and rebuilds `Wave59_2Core.lean`, `Wave59_2.lean`, and `Wave59_2Closure.lean` from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 24 reports use only `propext`, `Classical.choice`, and `Quot.sound`; `sorry`, `admit`, `native_decide`, and custom axioms are rejected.
