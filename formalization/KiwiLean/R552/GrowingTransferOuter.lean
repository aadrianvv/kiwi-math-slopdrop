import KiwiLean.R552.GrowingTransferParameters
import KiwiLean.R552.BernoulliArcComparison

/-! # Gaussian decay away from the central arc and the final strict error budget -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552

theorem transfer_outer_bound {P Q : Multiset ℝ} {D t θ : ℝ} (ht : 1 ≤ t) (hD : 0 ≤ D)
    (hP : t^64/144 ≤ bernoulliVariance P) (hQ : t^64/144 ≤ bernoulliVariance Q)
    (hθ : transferRadius t ≤ |θ|) (hθ' : |θ| ≤ Real.pi) :
    ‖(Real.exp (-D):ℂ)*(bernoulliCF Q θ-bernoulliCF P θ)‖ ≤ transferTail t := by
  have hp := Real.pi_pos
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hu : (transferRadius t)^2 ≤ θ^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (by unfold transferRadius; positivity) hθ 2
  have hg (S : Multiset ℝ) (hv : t^64/144 ≤ bernoulliVariance S) :
      ‖bernoulliCF S θ‖ ≤ Real.exp (-transferGaussianConstant*t^16) := by
    have hv' : 0 ≤ bernoulliVariance S := le_trans (by positivity) hv
    refine (norm_bernoulliCF_gaussian S hv' hθ').trans (Real.exp_le_exp.mpr ?_)
    have hl := mul_le_mul_of_nonneg_left (mul_le_mul hv hu (sq_nonneg _) hv')
      (show 0 ≤ 2/Real.pi^2 by positivity)
    have he : 2/Real.pi^2*(t^64/144*transferRadius t^2) = transferGaussianConstant*t^16 := by
      unfold transferGaussianConstant transferRadius
      field_simp
      norm_num
    rw [he] at hl
    simpa only [neg_mul,mul_assoc,neg_le_neg_iff] using hl
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hD))).trans ?_
  rw [transferTail,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hg Q hQ) (hg P hP))

private theorem transfer_gap_floor {A : ℕ} {t D : ℝ} (ht : 1 ≤ t)
    (hmin : 1/t^A ≤ D) (hmax : D ≤ t) :
    1/(2*t^(A+1)) ≤ 1-Real.exp (-D) := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hmin
  have he : Real.exp (-D) ≤ 1/(D+1) := by
    rw [Real.exp_neg,← one_div (Real.exp D)]
    exact one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp D)
  calc
    _ = (1/t^A)/(2*t) := by rw [pow_succ]; field_simp
    _ ≤ D/(D+1) := div_le_div₀ hd.le hmin (by positivity) (by linarith only [ht,hmax])
    _ = 1-1/(D+1) := by field_simp; ring
    _ ≤ _ := sub_le_sub_left he 1

theorem transfer_budget {A : ℕ} {t D b : ℝ} (ht : AdmissibleTransfer A t)
    (hmin : 1/t^A ≤ D) (hmax : D ≤ t) (hb : transferCentralConstant/t^32 ≤ b) :
    2*transferRadius t*(2*(1-Real.exp (-D))*transferError t)+2*Real.pi*transferTail t <
      2*Real.pi*(1-Real.exp (-D))*b := by
  have ht' : 0 < t := zero_lt_one.trans_le ht.one_le
  have hc := transferCentralConstant_pos
  have hp := Real.pi_pos
  have hgap := transfer_gap_floor ht.one_le hmin hmax
  have hg : 0 < 1-Real.exp (-D) := lt_of_lt_of_le (by positivity) hgap
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb
  have h₁ : 4*transferRadius t*transferError t ≤ Real.pi*b/2 := by
    refine ht.inner_small.trans ?_
    have h := mul_le_mul_of_nonneg_left hb hp.le
    exact le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2))
  have h₂ : 4*transferTail t ≤ (1-Real.exp (-D))*b := by
    calc
      _ ≤ 4*(transferCentralConstant/(8*t^(A+33))) :=
        mul_le_mul_of_nonneg_left ht.outer_small (by norm_num)
      _ = 1/(2*t^(A+1)) * (transferCentralConstant/t^32) := by
        rw [show A+33 = A+1+32 by omega,pow_add _ (A+1) 32]
        field_simp
        norm_num
      _ ≤ _ := mul_le_mul hgap hb (by positivity) hg.le
  linarith only [mul_le_mul_of_nonneg_left h₁ hg.le,mul_le_mul_of_nonneg_left h₂ hp.le,
    mul_pos (mul_pos hp hg) hb']

#print axioms transfer_outer_bound
#print axioms transfer_budget
end KiwiLean.R552
