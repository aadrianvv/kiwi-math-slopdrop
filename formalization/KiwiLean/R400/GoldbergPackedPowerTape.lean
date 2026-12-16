import KiwiLean.R400.GoldbergPackedPowerBounds
import KiwiLean.R400.GoldbergMajorantTape

/-!
# Use the reflected arithmetic in the unchanged original cache certificate

The cache still checks the original rounded power relation. A batch
producer may certify each successive packed radix value instead, then
apply this bridge with the single original base-mass bound.
-/

set_option autoImplicit false

namespace KiwiLean.R400.GoldbergPackedPowerTape

open GoldbergPackedConvolution GoldbergPackedPowerBounds MajorantTape

theorem prefixLast_eq_originalPower {base : PackedMajorantRow} {divisor : ℕ → ℕ}
    {k : ℕ} {rows : List PackedMajorantRow} {last : PackedMajorantRow}
    (checked : PowerPrefix base divisor k rows last) :
    last = packedPower base divisor k := by
  induction checked with
  | zero => rfl
  | snoc _ step previous => rw [packedPower, ← previous, step]

/-- Keep the old `PowerPrefix` certificate while computing its new step
by radix packing. Existing acceptance and soundness lemmas still consume
the original rounding relation, and only the base row mass is added here. -/
theorem PowerPrefix.snoc_radix {base : PackedMajorantRow} {divisor : ℕ → ℕ}
    {k : ℕ} {rows : List PackedMajorantRow} {last next : PackedMajorantRow}
    (baseMass : rowMass base ≤ majorantScale) (positive : ∀ i, 0 < divisor (i + 1))
    (checked : PowerPrefix base divisor k rows last)
    (radixStep : packedCyclicDivViaRadix (divisor (k + 1)) last base = next) :
    PowerPrefix base divisor (k + 1) (rows ++ [next]) next := by
  have lastBound : ∀ r : Fin 20, packedSlot last r ≤ majorantScale := by
    rw [prefixLast_eq_originalPower checked]
    exact packedPower_slot_le_scale base baseMass divisor positive k
  have same := packedCyclicDivViaRadix_eq (divisor (k + 1)) last base lastBound
    (fun r => (slot_le_mass base r).trans baseMass)
  exact .snoc checked (same.symm.trans radixStep)

end KiwiLean.R400.GoldbergPackedPowerTape

#print axioms KiwiLean.R400.GoldbergPackedPowerTape.PowerPrefix.snoc_radix
