import KiwiLean.R400.GoldbergPackedConvolution

/-!
# Input bounds for every original rounded power, from the existing mass guard

The primitive radix theorem bounds its input slots. For the original P/Q
power recursion, we only need the actual base row's accepted mass bound:
a cyclic coefficient is at most one scale times that mass, and upward
rounding with a positive divisor cannot put a slot above the scale.
-/

set_option autoImplicit false

namespace KiwiLean.R400.GoldbergPackedPowerBounds

open Finset GoldbergPackedConvolution

private theorem rowMass_eq_sum (row : PackedMajorantRow) :
    rowMass row = ∑ j : Fin 20, packedSlot row j := by
  have eq := List.sum_toFinset (packedSlot row) (List.nodup_finRange 20)
  rw [List.toFinset_finRange] at eq
  exact eq.symm

/-- Every nonnegative slot is bounded by the mass of its own row. -/
theorem slot_le_mass (row : PackedMajorantRow) (i : Fin 20) :
    packedSlot row i ≤ rowMass row := by
  rw [rowMass_eq_sum]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (packedSlot row j)) (Finset.mem_univ i)

private theorem upwardDiv_le_of_le_mul {value den cap : ℕ} (h : value ≤ den * cap) :
    upwardDiv value den ≤ cap := by
  have quotient := Nat.div_le_of_le_mul h
  by_cases zero : value % den = 0
  · simpa only [upwardDiv, zero, ↓reduceIte, add_zero] using quotient
  · have strict : value / den < cap := by
      by_contra! lower
      have eq := le_antisymm quotient lower
      have reconstruction := Nat.mod_add_div value den
      rw [eq] at reconstruction
      omega
    simpa only [upwardDiv, zero, ↓reduceIte, Nat.succ_eq_add_one] using
      Nat.succ_le_of_lt strict

/-- One original cyclic step preserves the slot bound when the fixed
right-hand row has total mass at most the original fixed-point scale. -/
theorem rounded_slot_le_scale (divisor : ℕ) (positive : 0 < divisor)
    (a base : PackedMajorantRow)
    (bound : ∀ i : Fin 20, packedSlot a i ≤ majorantScale)
    (baseMass : rowMass base ≤ majorantScale) (r : Fin 20) :
    packedSlot (packedRoundedCyclicDiv divisor a base) r ≤ majorantScale := by
  have formula := packedRoundedCyclicDiv_slot divisor a base r
  change packedSlot (packedRoundedCyclicDiv divisor a base) r =
    upwardDiv (∑ j : Fin 20, packedSlot a j * packedSlot base (r - j))
      (majorantScale * divisor) at formula
  rw [formula]
  apply upwardDiv_le_of_le_mul
  have related :
      (∑ j : Fin 20, packedSlot base (r - j)) = rowMass base := by
    rw [rowMass_eq_sum]
    exact Fintype.sum_equiv (Equiv.subLeft r) _ _ fun _ => rfl
  calc
    _ ≤ ∑ j : Fin 20, majorantScale * packedSlot base (r - j) :=
      Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (bound j)
    _ = majorantScale * rowMass base := by rw [← Finset.mul_sum, related]
    _ ≤ majorantScale * majorantScale := Nat.mul_le_mul_left _ baseMass
    _ ≤ (majorantScale * divisor) * majorantScale :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ positive)

/-- All existing cached powers stay slot-bounded starting at the exact
packed identity. No extra per-cache input validation is required. -/
theorem packedPower_slot_le_scale (base : PackedMajorantRow) (baseMass : rowMass base ≤ majorantScale)
    (divisor : ℕ → ℕ) (positive : ∀ k, 0 < divisor (k + 1)) (k : ℕ) (r : Fin 20) :
    packedSlot (packedPower base divisor k) r ≤ majorantScale := by
  induction k generalizing r with
  | zero =>
    simp only [packedPower, packedIdentity, packedSlot, Vector.getElem_ofFn]
    split <;> omega
  | succ k ih =>
    exact rounded_slot_le_scale (divisor (k + 1)) (positive k) _ base ih baseMass r

/-- Any step of the exact original recursion can use the radix evaluator
once the initial row's mass and the positive divisors are established. -/
theorem packedPower_step_via_radix (base : PackedMajorantRow) (baseMass : rowMass base ≤ majorantScale)
    (divisor : ℕ → ℕ) (positive : ∀ k, 0 < divisor (k + 1)) (k : ℕ) :
    packedCyclicDivViaRadix (divisor (k + 1)) (packedPower base divisor k) base =
      packedPower base divisor (k + 1) :=
  packedCyclicDivViaRadix_eq _ _ _
    (packedPower_slot_le_scale base baseMass divisor positive k)
    (fun i => (slot_le_mass base i).trans baseMass)

private theorem mass_le_scale_of_cap {row : PackedMajorantRow} {cap : ℚ}
    (checked : (rowMass row : ℚ) < (majorantScale : ℚ) * cap) (cap_le : cap ≤ 1) :
    rowMass row ≤ majorantScale := by
  have h : (rowMass row : ℚ) ≤ (majorantScale : ℚ) := by
    have scaled := mul_le_mul_of_nonneg_left cap_le (Nat.cast_nonneg (α := ℚ) majorantScale)
    simpa only [mul_one] using checked.le.trans scaled
  exact_mod_cast h

/-- A genuine successful original guard bounds both of its base masses
by the scale, so the new evaluator needs no invented mass premise. -/
theorem acceptedGuard_base_masses {t k : ℕ} {lower upper : ℤ} {P Q D₀ : PackedMajorantRow}
    (accepted : (guardedMajorantRow t k lower upper P Q D₀).isOk = true) :
    rowMass P ≤ majorantScale ∧ rowMass Q ≤ majorantScale := by
  unfold guardedMajorantRow at accepted
  split at accepted
  next rejected => contradiction
  next domain =>
    split at accepted
    next rejected => contradiction
    next mass =>
      have checked := not_not.mp mass
      exact ⟨mass_le_scale_of_cap checked.1 (by norm_num [majorantPCap]),
        mass_le_scale_of_cap checked.2 (by norm_num [majorantQCap])⟩

end KiwiLean.R400.GoldbergPackedPowerBounds

#print axioms KiwiLean.R400.GoldbergPackedPowerBounds.packedPower_step_via_radix
#print axioms KiwiLean.R400.GoldbergPackedPowerBounds.acceptedGuard_base_masses
