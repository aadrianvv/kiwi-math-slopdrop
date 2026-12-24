module

public import KiwiLean.S0714.Entrance

@[expose] public section

namespace KiwiLean.S0714

open Elem Finset

noncomputable section

theorem card_le_two_mul_card_face (n : ℕ)
    (r : Fin (n + 1 + 1) → RankedOrder (Elem (Grid (n + 1) (gridN (n + 1)))))
    (hr : IsRealizer (· ≤ ·) r) (γ : Fin (n + 1 + 1))
    (hγ : ∀ i, selectedColor (n + 1) r hr i ≠ γ) :
    Fintype.card (Fin (n + 1) → Fin (gridM (n + 1))) ≤
      2 * Fintype.card (Fin (n + 1) × Fin (n + 1) × (Fin n → Fin (gridM (n + 1)))) := by
  classical
  let P : (Fin (n + 1) → Fin (gridM (n + 1))) → Prop :=
    fun w => IsPlus (n + 1) (Nat.succ_pos n) r hr γ w
  let fPlus : {w // P w} →
      Fin (n + 1) × Fin (n + 1) × (Fin n → Fin (gridM (n + 1))) :=
    fun w => entranceFace n r hr γ hγ w.val
  let fMinus : {w // ¬P w} →
      Fin (n + 1) × Fin (n + 1) × (Fin n → Fin (gridM (n + 1))) :=
    fun w => entranceFace n r hr γ hγ w.val
  have hfp : Function.Injective fPlus := by
    rintro ⟨w, hw⟩ ⟨v, hv⟩ h
    apply Subtype.ext
    exact eq_of_entranceFace_eq_of_plus n r hr γ hγ hw hv h
  have hfm : Function.Injective fMinus := by
    rintro ⟨w, hw⟩ ⟨v, hv⟩ h
    apply Subtype.ext
    exact eq_of_entranceFace_eq_of_not_plus n r hr γ hγ hw hv h
  have hplus := Fintype.card_le_of_injective fPlus hfp
  have hminus := Fintype.card_le_of_injective fMinus hfm
  have hpartition : Fintype.card {w // P w} + Fintype.card {w // ¬P w} =
      Fintype.card (Fin (n + 1) → Fin (gridM (n + 1))) := by
    simpa only [Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl P)
  omega

theorem card_interior (n : ℕ) :
    Fintype.card (Fin (n + 1) → Fin (gridM (n + 1))) = gridM (n + 1) ^ (n + 1) := by
  simp

theorem card_face (n : ℕ) :
    Fintype.card (Fin (n + 1) × Fin (n + 1) × (Fin n → Fin (gridM (n + 1)))) =
      (n + 1) ^ 2 * gridM (n + 1) ^ n := by
  simp [Fintype.card_prod, pow_two, Nat.mul_assoc]

theorem card_power_le (n : ℕ)
    (r : Fin (n + 1 + 1) → RankedOrder (Elem (Grid (n + 1) (gridN (n + 1)))))
    (hr : IsRealizer (· ≤ ·) r) (γ : Fin (n + 1 + 1))
    (hγ : ∀ i, selectedColor (n + 1) r hr i ≠ γ) :
    gridM (n + 1) ^ (n + 1) ≤ 2 * (n + 1) ^ 2 * gridM (n + 1) ^ n := by
  have h := card_le_two_mul_card_face n r hr γ hγ
  rw [card_interior, card_face] at h
  simpa only [Nat.mul_assoc] using h

theorem not_card_power_le (n : ℕ) :
    ¬gridM (n + 1) ^ (n + 1) ≤ 2 * (n + 1) ^ 2 * gridM (n + 1) ^ n := by
  rw [Nat.pow_succ]
  have hfactor : 2 * (n + 1) ^ 2 < gridM (n + 1) := by
    unfold gridM
    omega
  have hpos : 0 < gridM (n + 1) ^ n := Nat.pow_pos (gridM_pos _)
  have hstrict := Nat.mul_lt_mul_of_pos_right hfactor hpos
  rw [Nat.mul_comm (gridM (n + 1)) (gridM (n + 1) ^ n)] at hstrict
  exact not_le_of_gt hstrict

theorem not_hasRealizer_succ (n : ℕ)
    (h : HasRealizer (· ≤ ·) (n + 1 + 1) (V := Elem (Grid (n + 1) (gridN (n + 1))))) :
    False := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨γ, hγ⟩ := exists_spareColor (n + 1) r hr
  exact not_card_power_le n (card_power_le n r hr γ hγ)

theorem not_hasRealizer_of_le (n : ℕ) {k : ℕ} (hk : k ≤ n + 1 + 1)
    (h : HasRealizer (· ≤ ·) k (V := Elem (Grid (n + 1) (gridN (n + 1))))) : False := by
  have hkpos : 0 < k := realizer_pos h
    (a := base (gridBottom (n + 1))) (b := x (gridBottom (n + 1))) (by
      change ¬False
      simp)
  exact not_hasRealizer_succ n (h.pad hkpos hk)

theorem le_of_hasRealizer (n : ℕ) {k : ℕ}
    (h : HasRealizer (· ≤ ·) k (V := Elem (Grid (n + 1) (gridN (n + 1))))) :
    n + 1 + 2 ≤ k := by
  by_contra! hk
  exact not_hasRealizer_of_le n (by omega) h

end

end KiwiLean.S0714
