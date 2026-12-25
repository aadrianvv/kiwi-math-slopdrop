# Audit 2.3 scope: exact minimum degree-six monomial covers

Status: ✅ `KiwiLean.Audit2_3.audit_2_3_ranked_closure` proves the complete ranked formula for every positive number of variables and passes the strict 16-module cold replay with 28 allowed-axiom reports.

## Ranked statement and Lean semantics

For every `n : ℕ` with `[NeZero n]`, the closure proves

```lean
minimumCover n = minimumColorClass n ∧
minimumCover n = (colorClass n).card ∧
(minimumCover n : ℤ) = L2 n
```

A degree-six monomial is an actual `Sym (ZMod n) 6`, and `IsCover C` says that every degree-five `Sym (ZMod n) 5` is multiset-contained in at least one member of the finite family `C`. `minimumCover` is the minimum cardinality over all such finite covers, not a bound for a restricted family. The closure identifies it with both the smallest residue-colour class and the explicit colour-one class, then with the integer Möbius/necklace formula `L2 n`.

The lower bound is proved locally by weighted incidence counts and the parity/mod-three defect inequalities. The colour-class count and Möbius arithmetic are also kernel-checked. The separate rational form `sextic_minimum_cover_rational` gives denominator `n+6` explicitly.

## Ranked boundary

This is the exact degree-six statement for every positive `n`. It does not claim other degrees, the unrestricted general conjecture, or a new proof of the external necklace reformulation. Earlier Python/MILP screens are sanity-only and are not premises of the Lean theorem.

## Verification

From `formalization/` run:

```bash
./replays/check-audit2-3-cold.sh
```

The replay checks all 16 source hashes and rebuilds every local module from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 28 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`; the script rejects `sorry`, `admit`, `native_decide`, and custom axioms.
