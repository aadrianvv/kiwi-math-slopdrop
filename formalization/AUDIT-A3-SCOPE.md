# Audit A3 scope: exact root-count stabilization onset

Status: ✅ `KiwiLean.AuditA3.audit_a3_ranked_closure` proves the complete ranked iff statement for every prime, positive degree, and nonnegative precision, and passes the strict 16-module cold replay with 32 allowed-axiom reports.

## Ranked statement and Lean semantics

For every `p d k : ℕ` with `p.Prime` and `0 < d`, the closure proves

```lean
maxRoots p d (k + d) = p ^ (d - 1) * maxRoots p d k ↔
  padicValNat p (d - 1).factorial ≤ k
```

`rootsMod p k f` is the actual finite set of residues in `range (p^k)` whose integer polynomial evaluation is divisible by `p^k`. `maxRoots p d k` maximizes its cardinality over all monic integer polynomials of `natDegree d`. This is a genuine maximum, not an unspecified recurrence value: `maxRoots_attained` supplies a maximizing polynomial and `rootCount_le_maxRoots` bounds every competitor.

The proof discharges every generic mass-law field locally in `monic_mass_laws`. The split recurrences, saturation, consecutive-block and translated-product bounds, induction, and exceptional binary comparison are all Lean theorems. The finite binary residual cases are checked in Lean with `decide +kernel`; no Python result is a premise.

## Ranked boundary

This is Question 2 of MathOverflow 515610 only. It does not claim the source's Questions 1 or 3, a formula for every individual root count, or non-monic polynomials.

## Verification

From `formalization/` run:

```bash
./replays/check-audit-a3-cold.sh
```

The replay checks all 16 source hashes and rebuilds every local module from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 32 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`; the script rejects `sorry`, `admit`, `native_decide`, and custom axioms. The large `smallCheck_all` certificate specifically uses `decide +kernel`.
