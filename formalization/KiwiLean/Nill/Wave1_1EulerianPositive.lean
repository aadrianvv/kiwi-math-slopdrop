import KiwiLean.Nill.Wave1_1EulerianSeries

open Polynomial
open scoped Polynomial
namespace KiwiLean.Wave1_1

theorem eulerian_coeff_succ (d k : ℕ) :
    (shiftedEulerian (d+1)).coeff (k+1) =
      ((d : ℝ)+1-k) * (shiftedEulerian d).coeff k +
       ((k : ℝ)+1) * (shiftedEulerian d).coeff (k+1) := by
  simp only [shiftedEulerian, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul]
  rw [sub_mul, coeff_sub, one_mul, coeff_derivative]
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

theorem eulerian_coeff_zero (d : ℕ) : (shiftedEulerian (d+1)).coeff 0 = 0 := by
  simp [shiftedEulerian, mul_assoc]

theorem eulerian_coeff_above (d k : ℕ) (h : d < k) :
    (shiftedEulerian d).coeff k = 0 := by
  induction d generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => simp [shiftedEulerian, coeff_one]
  | succ d ih =>
    cases k with
    | zero => omega
    | succ k => rw [eulerian_coeff_succ, ih k (by omega), ih (k+1) (by omega)]; ring

theorem eulerian_leading_coeff (d : ℕ) : (shiftedEulerian d).coeff d = 1 := by
  induction d with
  | zero => simp [shiftedEulerian]
  | succ d ih => rw [eulerian_coeff_succ, ih, eulerian_coeff_above d (d+1) (by omega)]; ring

theorem eulerian_coeff_positive (d k : ℕ) (hk : 0 < k) (hd : k ≤ d) :
    0 < (shiftedEulerian d).coeff k := by
  induction d generalizing k with
  | zero => omega
  | succ d ih =>
    by_cases h : k = d+1
    · subst k
      rw [eulerian_leading_coeff]
      norm_num
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have h₁ : (0 : ℝ) ≤ (shiftedEulerian d).coeff k := by
        by_cases hz : k = 0
        · subst k
          cases d with
          | zero => simp [shiftedEulerian]
          | succ d => simp [eulerian_coeff_zero]
        · exact (ih k (by omega) (by omega)).le
      have h₂ : (0 : ℝ) < (shiftedEulerian d).coeff (k+1) := ih _ (by omega) (by omega)
      have h₃ : (k : ℝ) ≤ d := by exact_mod_cast (show k ≤ d by omega)
      rw [eulerian_coeff_succ]
      apply add_pos_of_nonneg_of_pos
      · exact mul_nonneg (by linarith) h₁
      · exact mul_pos (by positivity) h₂

#print axioms eulerian_coeff_positive
end KiwiLean.Wave1_1


