import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
/-!
# Divided differences in the normalized binomial basis

Only the divisible-order initial range 12(k−1) ≤ qd is needed to
join the high-activity estimates. We use a weighted coefficient norm
in place of a sharp comparison with the Catalan kernel.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552.Initial

variable {D j r : ℕ}

def b (D j r : ℕ) : ℝ := (r.choose j:ℝ) / D.choose j

@[simp] lemma b_zero (D r : ℕ) : b D 0 r = 1 := by simp [b]
@[simp] lemma b_at_zero (D j : ℕ) : b D (j+1) 0 = 0 := by simp [b]
lemma b_last (hj : j ≤ D) : b D j D = 1 :=
  div_self (by exact_mod_cast Nat.choose_ne_zero hj)

private lemma step (j r : ℕ) :
    (r.choose (j+1):ℝ) * (j+1) = r.choose j * ((r:ℝ)-j) := by
  by_cases h : j ≤ r
  · have hh := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq r j)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub h] using hh
  · simp [Nat.choose_eq_zero_of_lt (by omega : r < j+1),
      Nat.choose_eq_zero_of_lt (by omega : r < j)]

lemma b_step (hj : j ≤ D) (hr : r ≤ D) :
    ((D:ℝ)-j) * b D (j+1) r = ((r:ℝ)-j) * b D j r := by
  rcases hj.eq_or_lt with he|hl
  · subst j
    rcases hr.eq_or_lt with he|hl
    · simp [he]
    · simp [b,Nat.choose_eq_zero_of_lt hl]
  · have h₁ : (D.choose j:ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hl.le
    have h₂ : (D.choose (j+1):ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hl
    unfold b
    field_simp
    linear_combination (r.choose (j+1):ℝ) * (step j D).symm +
      D.choose (j+1) * (step j r)

lemma b_pred (D j r : ℕ) :
    (r:ℝ) * b D j (r-1) = ((r:ℝ)-j) * b D j r := by
  cases r with
  | zero =>
    cases j <;> simp
  | succ r =>
    unfold b
    rw [← mul_div_assoc,← mul_div_assoc]
    congr 1
    push_cast
    by_cases h : j ≤ r+1
    · have h' := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq r j)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h] at h'
      push_cast at h'
      simpa only [mul_comm] using h'
    · simp [Nat.choose_eq_zero_of_lt (by omega : r < j),
        Nat.choose_eq_zero_of_lt (by omega : r+1 < j)]

lemma b_delta (hj : j ≤ D) (hr : r < D) :
    D * |b D j (r+1) - b D j r| ≤ (j:ℝ) := by
  cases j with
  | zero => simp
  | succ j =>
    have h₁ : 0 < (D.choose (j+1):ℝ) := by exact_mod_cast Nat.choose_pos hj
    have h₂ : D * (r.choose j:ℝ) ≤ D.choose (j+1) * (j+1:ℝ) := by
      obtain ⟨n,rfl⟩ : ∃ n, D = n+1 := ⟨D-1,by omega⟩
      exact_mod_cast (Nat.mul_le_mul_left (n+1)
        (Nat.choose_le_choose j (show r ≤ n by omega))).trans_eq (Nat.add_one_mul_choose_eq n j)
    unfold b
    rw [← sub_div,Nat.choose_succ_succ]
    push_cast
    rw [add_sub_cancel_right,abs_of_nonneg (by positivity),← mul_div_assoc,div_le_iff₀ h₁,mul_comm _ (D.choose (j+1):ℝ)]
    exact h₂

#print axioms b_delta
end KiwiLean.R552.Initial
