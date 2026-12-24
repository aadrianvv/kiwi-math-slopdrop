import KiwiLean.R400.RadixCyclicDigits
import KiwiLean.R400.CyclicMajorant

/-!
# Packed radix bridge for the existing twenty-slot majorant

The residue computation changes only how the exact nonnegative cyclic sum
is obtained. The fixed-point scale and the original upward division are
left alone. Bounds here concern the input slots, not an assumed equality
or an externally computed output.
-/

set_option autoImplicit false

namespace KiwiLean.R400.GoldbergPackedConvolution

open RadixCyclicDigits

/-- More than twenty products of two scale-bounded input slots, with an
extra unit of slack so the canonical residue cannot alias the modulus. -/
def packedRadix : ℕ := 2 ^ 256

/-- The cheaper exact twenty-slot computation, with the original rounding. -/
def packedCyclicDivViaRadix (divisor : ℕ) (a b : PackedMajorantRow) : PackedMajorantRow :=
  let raw := cyclicResidue packedRadix (packedSlot a) (packedSlot b)
  Vector.ofFn fun r : Fin 20 =>
    upwardDiv (digit packedRadix raw r.val) (majorantScale * divisor)

theorem radix_large_enough : 20 * majorantScale * majorantScale + 1 < packedRadix := by
  decide +kernel

private theorem viaRadix_slot (divisor : ℕ) (a b : PackedMajorantRow) (r : Fin 20) :
    packedSlot (packedCyclicDivViaRadix divisor a b) r =
      upwardDiv (digit packedRadix (cyclicResidue packedRadix (packedSlot a) (packedSlot b)) r.val)
        (majorantScale * divisor) := by
  simp only [packedSlot, packedCyclicDivViaRadix, Vector.getElem_ofFn]

private theorem original_slot (divisor : ℕ) (a b : PackedMajorantRow) (r : Fin 20) :
    packedSlot (packedRoundedCyclicDiv divisor a b) r =
      upwardDiv (cyclicCoeff (packedSlot a) (packedSlot b) r) (majorantScale * divisor) := by
  let term := fun j : Fin 20 => packedSlot a j * packedSlot b (r - j)
  have sumEq := List.sum_toFinset term (List.nodup_finRange 20)
  rw [List.toFinset_finRange] at sumEq
  simp only [packedSlot, packedRoundedCyclicDiv, Vector.getElem_ofFn]
  change upwardDiv ((List.finRange 20).map term).sum _ = upwardDiv (∑ j : Fin 20, term j) _
  rw [sumEq]

/-- Exact equality of the two executable twenty-slot operations, under
one uniform bound on each nonnegative input. The divisor and rounding
rule are the same on both sides, with no separate numeric approximation. -/
theorem packedCyclicDivViaRadix_eq (divisor : ℕ) (a b : PackedMajorantRow)
    (boundA : ∀ r : Fin 20, packedSlot a r ≤ majorantScale)
    (boundB : ∀ r : Fin 20, packedSlot b r ≤ majorantScale) :
    packedCyclicDivViaRadix divisor a b = packedRoundedCyclicDiv divisor a b := by
  apply Vector.ext
  intro i hi
  let r : Fin 20 := ⟨i, hi⟩
  change packedSlot (packedCyclicDivViaRadix divisor a b) r =
    packedSlot (packedRoundedCyclicDiv divisor a b) r
  rw [viaRadix_slot, original_slot,
    cyclicResidue_digit (packedSlot a) (packedSlot b) boundA boundB radix_large_enough r]

end KiwiLean.R400.GoldbergPackedConvolution
