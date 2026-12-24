import KiwiLean.R229.Ratio
import Mathlib.Tactic

set_option maxHeartbeats 1000000

namespace KiwiLean.R229
open Finset

/-- The total coordinatewise distance between nested exponent boxes. -/
def boxDiff {r : ℕ} (C A : Fin r → ℕ) : ℕ := ∑ i, (A i - C i)

theorem eq_of_boxDiff_eq_zero {r : ℕ} {C A : Fin r → ℕ}
    (hle : ∀ i, C i ≤ A i) (hd : boxDiff C A = 0) : C = A := by
  rw [boxDiff] at hd
  have h := (Finset.sum_eq_zero_iff).mp hd
  funext i
  have hi := h i (Finset.mem_univ i)
  have hle' := hle i
  omega

theorem boxDiff_update_lt {r : ℕ} {C A : Fin r → ℕ}
    (hle : ∀ i, C i ≤ A i) {i : Fin r} (hi : C i < A i) :
    boxDiff (Function.update C i (C i + 1)) A < boxDiff C A := by
  classical
  apply Finset.sum_lt_sum (s := Finset.univ)
  · intro j hj
    by_cases hji : j = i
    · subst j
      simp only [Function.update_self]
      have hle' := hle i
      omega
    · rw [Function.update_of_ne hji]
  · refine ⟨i, Finset.mem_univ i, ?_⟩
    simp only [Function.update_self]
    omega

theorem D_pos_of_nested_of_product_pos {r : ℕ} {C B A : Fin r → ℕ}
    (hCB : ∀ i, C i ≤ B i) (hBA : ∀ i, B i ≤ A i) {k ℓ : ℤ} (hk : k ≤ ℓ)
    (hpos : 0 < D C ℓ * D A k) : 0 < D B k ∧ 0 < D B ℓ := by
  have hCpos : 0 < D C ℓ := by
    by_contra hn
    have hz : D C ℓ = 0 := le_antisymm (le_of_not_gt hn) (D_nonneg r C ℓ)
    rw [hz, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have hApos : 0 < D A k := by
    by_contra hn
    have hz : D A k = 0 := le_antisymm (le_of_not_gt hn) (D_nonneg r A k)
    rw [hz, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨hC2, hCn, hCcoord⟩ := (D_pos_iff r C ℓ).mp hCpos
  obtain ⟨hA2, hAn, hAcoord⟩ := (D_pos_iff r A k).mp hApos
  have hCBn : nint C ≤ nint B := nint_mono hCB
  have hBAn : nint B ≤ nint A := nint_mono hBA
  constructor
  · rw [D_pos_iff]
    refine ⟨by omega, by omega, fun i ↦ ?_⟩
    exact le_trans (by exact_mod_cast hBA i) (hAcoord i)
  · rw [D_pos_iff]
    refine ⟨by omega, by omega, fun i ↦ ?_⟩
    exact le_trans (le_trans (by exact_mod_cast hBA i) (hAcoord i)) hk

theorem D_ratio_chain {r : ℕ} {C B A : Fin r → ℕ} {k ℓ : ℤ}
    (hCB : D C ℓ * D B k ≤ D C k * D B ℓ)
    (hBA : D B ℓ * D A k ≤ D B k * D A ℓ) (hBk : 0 < D B k) :
    D C ℓ * D A k ≤ D C k * D A ℓ := by
  apply le_of_mul_le_mul_right _ hBk
  calc
    (D C ℓ * D A k) * D B k = (D C ℓ * D B k) * D A k := by ring
    _ ≤ (D C k * D B ℓ) * D A k :=
      mul_le_mul_of_nonneg_right hCB (D_nonneg r A k)
    _ = D C k * (D B ℓ * D A k) := by ring
    _ ≤ D C k * (D B k * D A ℓ) :=
      mul_le_mul_of_nonneg_left hBA (D_nonneg r C k)
    _ = (D C k * D A ℓ) * D B k := by ring

theorem D_ratio_nested_aux (r : ℕ) : ∀ (n : ℕ) (C A : Fin r → ℕ),
    (∀ i, C i ≤ A i) → boxDiff C A ≤ n → ∀ {k ℓ : ℤ}, k ≤ ℓ →
      D C ℓ * D A k ≤ D C k * D A ℓ := by
  cases r with
  | zero =>
      intro n C A hle hd k ℓ hk
      have hCA : C = A := by funext i; exact i.elim0
      subst A
      exact (mul_comm _ _).le
  | succ r =>
      intro n
      induction n with
      | zero =>
          intro C A hle hd k ℓ hk
          have hCA : C = A := eq_of_boxDiff_eq_zero hle (by omega)
          subst A
          exact (mul_comm _ _).le
      | succ n ih =>
          intro C A hle hd k ℓ hk
          by_cases hCA : C = A
          · subst A
            exact (mul_comm _ _).le
          · have hex : ∃ i, C i < A i := by
              by_contra hn
              apply hCA
              funext i
              exact Nat.le_antisymm (hle i) (Nat.le_of_not_gt (by
                intro hi
                apply hn
                exact ⟨i, hi⟩))
            obtain ⟨i, hi⟩ := hex
            let B : Fin (r + 1) → ℕ := Function.update C i (C i + 1)
            have hCB : ∀ j, C j ≤ B j := by
              intro j
              by_cases hji : j = i
              · subst j
                simp [B]
              · simp [B, Function.update_of_ne hji]
            have hBA : ∀ j, B j ≤ A j := by
              intro j
              by_cases hji : j = i
              · subst j
                simp only [B, Function.update_self]
                omega
              · simp [B, Function.update_of_ne hji, hle j]
            have hdiff : boxDiff B A < boxDiff C A := by
              exact boxDiff_update_lt hle hi
            have hstep : D C ℓ * D B k ≤ D C k * D B ℓ := by
              exact D_ratio_step C i hk
            have hrec : D B ℓ * D A k ≤ D B k * D A ℓ := by
              exact ih B A hBA (by omega) hk
            by_cases hz : D C ℓ * D A k = 0
            · rw [hz]
              exact mul_nonneg (D_nonneg (r + 1) C k) (D_nonneg (r + 1) A ℓ)
            · have hpos : 0 < D C ℓ * D A k :=
                lt_of_le_of_ne (mul_nonneg (D_nonneg (r + 1) C ℓ) (D_nonneg (r + 1) A k))
                  (Ne.symm hz)
              have hB := D_pos_of_nested_of_product_pos hCB hBA hk hpos
              exact D_ratio_chain hstep hrec hB.1

/-- **Lemma 4 (4), complete for arbitrary nested boxes.** -/
theorem D_ratio_nested {r : ℕ} (C A : Fin r → ℕ) (hle : ∀ i, C i ≤ A i)
    {k ℓ : ℤ} (hk : k ≤ ℓ) : D C ℓ * D A k ≤ D C k * D A ℓ := by
  exact D_ratio_nested_aux r (boxDiff C A) C A hle le_rfl hk

#print axioms KiwiLean.R229.eq_of_boxDiff_eq_zero
#print axioms KiwiLean.R229.boxDiff_update_lt
#print axioms KiwiLean.R229.D_pos_of_nested_of_product_pos
#print axioms KiwiLean.R229.D_ratio_chain
#print axioms KiwiLean.R229.D_ratio_nested

end KiwiLean.R229
