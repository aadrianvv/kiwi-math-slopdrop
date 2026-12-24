# Wave 33.1 scope: printed Archer–Laudone period equivalence is false

Status: ✅ `KiwiLean.Wave33_1.wave33_1_ranked_closure` proves the complete ranked statement and passes the strict two-module cold kernel replay with 3 allowed-axiom reports.

## Ranked statement and Lean semantics

The ranked row is specifically the printed per-`n` Archer–Laudone Conjecture 32, false in both directions, with an additional exponent coprime to six. The separate all-`n` variant is not decided and is not claimed.

`count n k` is computed from `(List.range n).permutations'`, with `enumeration` proving that these are exactly the permutations of `List.range n` without duplicates. `avoids123` tests all three-element sublists, and `theta` is the documented cycle transformation. Thus the counterexamples concern the actual permutation counts, not an abstract unrelated recurrence.

The closure conjoins:

```text
¬ (∀ n ≥ 1, ∀ i ≥ 1,
  (count n i = count n 1 ↔ count n (3*i) = count n 3))

Nat.Coprime 7 6 ∧ count 7 7 = count 7 1 ∧ count 7 (3*7) ≠ count 7 3.
```

The first conjunct is witnessed at `n = 3`, `i = 3` by the kernel-checked values `count 3 1 = 2`, `count 3 3 = 5`, and `count 3 9 = 5`. The second uses the kernel-checked values `count 7 1 = count 7 7 = count 7 3 = 0` and `count 7 21 = 2`, with `Nat.Coprime 7 6` proved separately.

## Computation and premises

All finite enumeration is performed by Lean kernel reduction using `decide +kernel`. The size-seven computation is split into twenty blocks to bound reduction memory. No `native_decide`, external executable, or unproved enumeration premise is used. The all-`n` sequence-level variant has different quantifiers and remains outside the ranked row.

## Verification

From `formalization/` run:

```bash
./replays/check-wave33-1.sh
```

The replay checks source hashes and rebuilds both modules from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All three axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`; `sorry`, `admit`, `native_decide`, and custom axioms are rejected. No ranked obligation remains.
