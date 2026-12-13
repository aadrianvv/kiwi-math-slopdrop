module
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Transfer from the classical PNT error for ψ to the uniform estimates
for θ used to pair the prime indices. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Real Asymptotics

private lemma exp_error {c : ℝ} (hc : 0 < c) (A : ℕ) :
    (fun x : ℝ => x * exp (-c * (log x) ^ ((1 : ℝ) / 10))) =o[atTop]
      (fun x => x / (log x)^A) := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop hc (-10*(A:ℝ))).comp_tendsto
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).comp tendsto_log_atTop)
  apply isLittleO_iff.mpr
  intro ε hε
  filter_upwards [h.bound hε, eventually_gt_atTop 1] with x hx hx'
  have hl := log_pos hx'
  have hp : 0 < x := by linarith
  simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    abs_of_pos (rpow_pos_of_pos (rpow_pos_of_pos hl _) _)] at hx
  rw [← rpow_mul hl.le,show (1:ℝ)/10 * (-10*(A:ℝ)) = -(A:ℝ) by ring,
    rpow_neg hl.le,rpow_natCast] at hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left hx hp.le).trans_eq (by ring)

private lemma sqrt_error (A : ℕ) :
    sqrt =o[atTop] (fun x : ℝ => x / (log x)^A) := by
  apply isLittleO_iff.mpr
  intro ε hε
  filter_upwards [(isLittleO_log_rpow_rpow_atTop (A:ℝ)
    (by norm_num : (0:ℝ) < 1/2)).bound hε,eventually_gt_atTop 1] with x hx hx'
  have hl := log_pos hx'
  have hp : 0 < x := by linarith
  rw [rpow_natCast, ← sqrt_eq_rpow,Real.norm_eq_abs, Real.norm_eq_abs,abs_of_pos (by positivity),
    abs_of_pos (by positivity)] at hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),abs_of_pos (by positivity),
    ← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hx (sqrt_nonneg _)).trans_eq (by
    rw [← mul_assoc,mul_comm (√x) ε,mul_assoc,← sq,sq_sqrt hp.le])

theorem theta_of_medium_pnt (h : ∃ c > (0:ℝ),
    (Chebyshev.psi - id) =O[atTop]
      (fun x : ℝ => x * exp (-c * (log x) ^ ((1 : ℝ) / 10)))) (A : ℕ) :
    ∀ᶠ X : ℝ in atTop, |Chebyshev.theta X - X| ≤ X/(log X)^A := by
  obtain ⟨c,hc,hψ⟩ := h
  have hh := (hψ.trans_isLittleO (exp_error hc A)).sub
    (Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO (sqrt_error A))
  filter_upwards [hh.bound zero_lt_one,eventually_gt_atTop 1] with x hx hx'
  have hl := log_pos hx'
  have hp : 0 < x := by linarith
  simpa only [Pi.sub_apply,id_eq,Real.norm_eq_abs,sub_sub_sub_cancel_left,one_mul,
    abs_sub_comm x,abs_of_pos (by positivity : 0 < x/(log x)^A)] using hx

end KiwiLean.P16a
