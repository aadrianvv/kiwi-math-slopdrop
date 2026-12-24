import KiwiLean.S0006.Sampling
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! S0006: one pair of absolute constants gives an exponential estimate in
the full ambient dimension for both central and affine plane failure. -/
namespace KiwiLean.S0006

noncomputable def decay : ℝ := max rho (max capRho (1/2:ℝ))
noncomputable def expRate : ℝ := -Real.log decay
noncomputable def expFactor : ℝ := 873 / decay^2

lemma decay_pos : 0 < decay := rho_pos.trans_le (le_max_left _ _)
lemma decay_lt_one : decay < 1 := max_lt rho_lt_one (max_lt capRho_lt_one (by norm_num))
lemma expRate_pos : 0 < expRate := neg_pos.2 (Real.log_neg decay_pos decay_lt_one)
lemma expFactor_pos : 0 < expFactor := div_pos (by norm_num) (pow_pos decay_pos _)

lemma coefficients_bound (m : ℕ) (hm : 1 ≤ m) :
    3*latCoeff m + 3*angCoeff m ≤ expFactor*Real.exp (-expRate*(m+1:ℕ)) := by
  have h₁ : rho^m ≤ decay^m := pow_le_pow_left₀ rho_pos.le (le_max_left _ _) _
  have h₂ : (1/2:ℝ)^m ≤ decay^m := pow_le_pow_left₀ (by norm_num)
    ((le_max_right capRho (1/2:ℝ)).trans (le_max_right rho _)) _
  have h₃ : capRho^(m-1) ≤ decay^(m-1) := pow_le_pow_left₀ capRho_pos.le
    ((le_max_left capRho (1/2:ℝ)).trans (le_max_right rho _)) _
  have hp : decay^m = decay^(m-1)*decay := by
    conv_lhs => rw [show m=(m-1)+1 by omega]
    rw [pow_succ]
  have hp' : decay^m ≤ decay^(m-1) := by
    rw [hp]; nlinarith [mul_nonneg (pow_nonneg decay_pos.le (m-1)) (show 0 ≤ 1-decay by linarith [decay_lt_one])]
  have hb : 3*latCoeff m + 3*angCoeff m ≤ 873*decay^(m-1) := by
    unfold latCoeff angCoeff
    linarith
  calc
    _ ≤ 873*decay^(m-1) := hb
    _ = _ := by
      have he : Real.exp (-expRate*(m+1:ℕ)) = decay^(m+1) := by
        unfold expRate
        rw [neg_neg,mul_comm, Real.exp_nat_mul, Real.exp_log decay_pos]
      rw [he,show m+1=(m-1)+2 by omega,pow_add,expFactor]
      field_simp [decay_pos.ne']

lemma central_coefficients_bound (m : ℕ) (hm : 1 ≤ m) :
    2*latCoeff m + angCoeff m ≤ expFactor*Real.exp (-expRate*(m+1:ℕ)) := by
  have h := coefficients_bound m hm
  linarith [latCoeff_nonneg m,angCoeff_nonneg m]

end KiwiLean.S0006
