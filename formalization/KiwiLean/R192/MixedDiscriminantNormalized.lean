module

public import KiwiLean.R192.MixedDiscriminantPositivity

@[expose] public section

/-! # The normalized mixed discriminant and common conjugation -/

namespace KiwiLean.R192.MixedDiscriminantNormalized

open Matrix MvPolynomial RankOneMixedDiscriminant MixedDiscriminantExpansion
  MixedDiscriminantPermutation MixedDiscriminantPositivity
open scoped BigOperators
noncomputable section

variable {n : ℕ}

def mixed (A : Fin n → Slot n) : ℝ :=
  unnormalizedMixed A / (n.factorial : ℝ)

theorem mixed_const (A : Slot n) : mixed (fun _ => A) = A.det := by
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [mixed, unnormalizedMixed_eq_perm_sum]
  change (∑ _g : Equiv.Perm (Fin n), A.det) / (n.factorial : ℝ) = A.det
  simp [Fintype.card_perm, nsmul_eq_mul, hf]

theorem mixed_nonneg (A : Fin n → Slot n) (hA : ∀ i, (A i).PosSemidef) : 0 ≤ mixed A :=
  div_nonneg (unnormalizedMixed_nonneg_of_posSemidef A hA) (by positivity)

theorem mixed_update_mono (A : Fin n → Slot n) (k : Fin n) (B C : Slot n)
    (hA : ∀ i ≠ k, (A i).PosSemidef) (hDiff : (C - B).PosSemidef) :
    mixed (Function.update A k B) ≤ mixed (Function.update A k C) :=
  div_le_div_of_nonneg_right (unnormalizedMixed_update_mono A k B C hA hDiff) (by positivity)

theorem mixed_rankOne (V : Slot n) :
    mixed (rankOneSlots V) = V.det ^ 2 / (n.factorial : ℝ) := by
  rw [mixed, unnormalizedMixed_rankOne]

theorem mixed_permuted (A : Fin n → Slot n) (e : Equiv.Perm (Fin n)) :
    mixed (A ∘ e) = mixed A := by
  classical
  simp only [mixed, unnormalizedMixed_eq_perm_sum]
  congr 1
  let h : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun g => g.trans e
      invFun := fun g => g.trans e.symm
      left_inv := by intro g; ext j; simp
      right_inv := by intro g; ext j; simp }
  exact Fintype.sum_equiv h _ _ (fun _ => rfl)

private theorem matrix_slot_sum (A : Fin n → Slot n) :
    slotPolynomial A = ∑ i, (X i : MvPolynomial (Fin n) ℝ) •
      (C : ℝ →+* MvPolynomial (Fin n) ℝ).mapMatrix (A i) := by
  apply Matrix.ext
  intro j k
  simp only [slotPolynomial, Matrix.sum_apply, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul]

theorem mixed_common_conjugation (A : Fin n → Slot n) (U W : Slot n) (h : U * W = 1) :
    mixed (fun i => U * A i * W) = mixed A := by
  let c : ℝ →+* MvPolynomial (Fin n) ℝ := C
  have hs : slotPolynomial (fun i => U * A i * W) =
      c.mapMatrix U * slotPolynomial A * c.mapMatrix W := by
    rw [matrix_slot_sum, matrix_slot_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    change X i • c.mapMatrix (U * A i * W) =
      c.mapMatrix U * (X i • c.mapMatrix (A i)) * c.mapMatrix W
    rw [map_mul, map_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hd : (c.mapMatrix U).det * (c.mapMatrix W).det = 1 := by
    rw [← Matrix.det_mul, ← map_mul, h, map_one, Matrix.det_one]
  simp only [mixed, unnormalizedMixed, hs, Matrix.det_mul]
  rw [mul_right_comm, hd, one_mul]

end

end KiwiLean.R192.MixedDiscriminantNormalized
