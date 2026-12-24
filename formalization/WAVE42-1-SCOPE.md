# Wave 42.1 scope: sharp one-third translate packings

Status: ✅ `KiwiLean.Wave42_1.wave42_1_ranked_closure` proves the complete ranked statement and passes the strict two-module cold replay with 11 allowed-axiom reports.

## Ranked statement and Lean semantics

The ranked row asks for a sharp universal one-third disjoint-translate density guarantee for every prescribed tile size in finite solvable groups, including an ambient group with a sufficiently large solvable subgroup.

For every finite `G`, every solvable subgroup `H`, and every `1 ≤ s ≤ Nat.card H`, `exact_card_translate_packings` constructs actual sets `A B : Set G` with:

```text
Nat.card A = s
∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Disjoint (b • A) (b' • A)
Nat.card G ≤ 3 * Nat.card (B*A).
```

Thus the tile has exactly the prescribed size, all left translates are pairwise disjoint, and their union `B*A` has density at least one third. This is the literal set statement, not only the auxiliary factor-pair `IsPacking` predicate used in the construction.

For every real `c > 1/3`, `one_third_is_sharp_for_sets` supplies `d` and `s` such that `1 ≤ s ≤ Nat.card (SharpGroup d)` and every actual set packing in `SharpGroup d` with `Nat.card A = s` satisfies

```text
(Nat.card (B*A) : ℝ) < c * Nat.card (SharpGroup d).
```

`SharpGroup d` is the elementary abelian exponent-three group `Multiplicative (Fin (d+1) → ZMod 3)`, hence solvable. The exponent-three obstruction proves that no constant larger than one third works uniformly. The construction and sharpness therefore match exactly.

## Ranked boundary

The prime-restricted constants, the Pyber logarithmic-size corollary, and the parent approximate logarithmic problem are separate and are not claimed by this closure.

## Verification

From `formalization/` run:

```bash
./replays/check-wave42-1.sh
```

The replay checks source hashes and rebuilds `Wave42_1.lean` and `Wave42_1Closure.lean` from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. It requires the arithmetic, solvable-section, ambient packing, exponent obstruction, actual-set, sharpness, and final-closure reports; rejects `sorry`, `admit`, `native_decide`, and custom axioms; and confirms that all 11 reports use only `propext`, `Classical.choice`, and `Quot.sound`. No ranked obligation remains.
