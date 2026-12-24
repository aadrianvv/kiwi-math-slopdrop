import KiwiLean.R411.MiddleSteps
import KiwiLean.R411.LargeSigma

/-! # Product bounds with cubic exponents

Two elementary cubics telescope the exponential gains in the forward
and backward recurrences. The linear normalization in the forward
recurrence is controlled by one induction for the central binomial ratio.
-/
noncomputable section
namespace KiwiLean.R411.Middle
open Real Spline

variable {n j k : ℕ}

def fwd (n j : ℕ) :=
  (0.16/3*j-0.08) * ((j:ℝ)/n)^2

def rev (n j : ℕ) :=
  0.235*(j-1:ℝ)*((j:ℝ)/n) - 0.31/3*j*((j:ℝ)/n)^2

private theorem fwd_step (hn : 0 < n) :
    fwd n (j+1) ≤ fwd n j + 0.16*((j:ℝ)/n)^2 := by
  unfold fwd
  push_cast
  field_simp
  linarith

private theorem rev_step (hn : 0 < n) :
    rev n (j+1) ≤ rev n j + (0.47*((j:ℝ)/n)-0.31*((j:ℝ)/n)^2) := by
  unfold rev
  push_cast
  field_simp
  linarith

def binomRatio : ℕ → ℝ
  | 0 => 1
  | j+1 => binomRatio j * ((2*j+1)/(2*(j+1)))

theorem binomRatio_pos (j : ℕ) : 0 < binomRatio j := by
  induction j with
  | zero => norm_num [binomRatio]
  | succ j ih => rw [binomRatio]; positivity

theorem binomRatio_lower (hj : 0 < j) : 1/2 ≤ binomRatio j * √(j:ℝ) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num [binomRatio]
  | succ j hj ih =>
    rw [binomRatio,mul_assoc]
    refine ih.trans (mul_le_mul_of_nonneg_left ?_ (binomRatio_pos j).le)
    push_cast
    apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (by positivity)
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
    linarith

theorem forward_product (hn : 0 < n) (hk : 2*k ≤ n) :
    (4/(π*n))^k * binomRatio k * Real.exp (fwd n k) ≤ weight n k := by
  induction k with
  | zero =>
    have hn' : 0 < (n:ℝ) := by positivity
    simp [fwd,binomRatio,weight,D,hn'.ne',Nat.factorial_ne_zero]
  | succ k ih =>
    have hb := binomRatio_pos (k+1)
    refine le_trans ?_ (forward_step hk)
    calc
      _ ≤ (4/(π*n))^(k+1)*binomRatio (k+1)*
          Real.exp (fwd n k + 0.16*((k:ℝ)/n)^2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (fwd_step hn)) (by positivity)
      _ = ((4/(π*n))^k * binomRatio k * Real.exp (fwd n k)) * (2/(π*n)) *
          ((2*k+1)/(k+1)) * Real.exp (0.16*((k:ℝ)/n)^2) := by
        rw [Real.exp_add,pow_succ,binomRatio]
        field_simp; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)

theorem backward_product (hn : 0 < n) (hk : 2*k ≤ n) :
    (2*n/π)^k * Real.exp (rev n k) / sigma n ≤ weight n (n-k) := by
  have hs : 0 < sigma n := by unfold sigma; positivity
  induction k with
  | zero => simp [rev,weight,D_self_sigma hn,coeff_self hn]
  | succ k ih =>
    refine le_trans ?_ (backward_step hk)
    calc
      _ ≤ (2*n/π)^(k+1)*Real.exp (rev n k +
          (0.47*((k:ℝ)/n)-0.31*((k:ℝ)/n)^2)) / sigma n :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (rev_step hn)) (by positivity)) hs.le
      _ = ((2*n/π)^k * Real.exp (rev n k) / sigma n) * (2*n/π) *
          Real.exp (0.47*((k:ℝ)/n)-0.31*((k:ℝ)/n)^2) := by
        rw [Real.exp_add,pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)) (by positivity)

#print axioms forward_product
#print axioms backward_product

end KiwiLean.R411.Middle
