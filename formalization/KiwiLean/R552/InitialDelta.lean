import KiwiLean.R552.InitialDivided

/-! # A dimension-independent bound on the successive differences of each column -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552.Initial

variable {D j r : ℕ}

private lemma strand_delta (hj : j ≤ D) (hr : r < D) :
    D * |strand D j (r+1) - strand D j r| ≤ (j:ℝ)*(j+1)/2 := by
  induction j with
  | zero => simp [strand]
  | succ j ih =>
    rw [strand_succ,strand_succ,add_sub_add_comm]
    have ha := mul_le_mul_of_nonneg_left (abs_add_le (strand D j (r+1) - strand D j r)
      (b D (j+1) (r+1) - b D (j+1) r)) (Nat.cast_nonneg (α := ℝ) D)
    have hb := b_delta hj hr
    rw [mul_add] at ha
    push_cast at hb ⊢
    linarith only [ha,hb,ih (by omega)]

private lemma triangular_geometric (j : ℕ) :
    ((j:ℝ)+1)*(j+2)/2 ≤ 2*(2:ℝ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with he|hj
    · norm_num [he]
    · have h : 1 ≤ (j:ℝ) := by exact_mod_cast hj
      rw [pow_succ]
      push_cast
      nlinarith only [ih,h]

lemma tailImage_delta (hj : j ≤ D) (hr : r < D) :
    |tailImage D j (r+1)-tailImage D j r| ≤ 2*(2:ℝ)^j := by
  have ha := strand_delta hj hr
  have hb : ((D:ℝ)-j)*|b D (j+1) (r+1) - b D (j+1) r| ≤ (j:ℝ)+1 := by
    rcases hj.eq_or_lt with he|hl
    · subst j; simp; positivity
    · refine (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _))
        (abs_nonneg _)).trans ?_
      simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_succ] using b_delta (j := j+1) hl hr
  rw [tailImage,tailImage,add_sub_add_comm,← mul_sub,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hj : (j:ℝ) ≤ D))]
  linarith only [ha,hb,triangular_geometric j]

#print axioms tailImage_delta
end KiwiLean.R552.Initial
