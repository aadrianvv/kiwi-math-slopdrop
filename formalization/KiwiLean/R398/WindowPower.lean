import KiwiLean.R398.WiredAssembly
import KiwiLean.R398.MesoscopicRate

/-! The inverse-transform argument with the actual explicit window
retained in the statement, so its uniform positive lower bound can
also be used in the attachment. Existing estimates and constants are
reused verbatim. -/

namespace KiwiLean.R398.Arm.Transform

open KiwiLean.R404.Triangular Set Filter Real
open scoped Topology
noncomputable section

theorem window_power_of_transform {c : ℝ} (cp : 0 < c) (power : TransformPower c) :
    ∃ k γ η : ℝ, 0 < k ∧ 0 < γ ∧ γ < 1 ∧ 0 < η ∧ MesoscopicPower window k γ η := by
  obtain ⟨A,S,ap,est⟩ := power
  obtain ⟨B,bp,err⟩ := frequency_error
  let γ := min (c/4) (1/2)
  have gp : 0 < γ := by unfold γ; positivity
  have small : γ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have slack : 4*γ ≤ c := by unfold γ; linarith [min_le_left (c/4) (1/2)]
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop gp).eventually (eventually_ge_atTop (3:ℝ)))
  let K := ((9*(1/3:ℝ)^(-c))*A*cost + B*(1/3:ℝ)^(-(1/2:ℝ))) / lead
  have pos := lead_positive.1
  have nn := cost_nonneg
  have kp : 0 < K := by unfold K; positivity
  refine ⟨lead,γ,γ/2,pos,gp,small,by positivity,K,kp,?_⟩
  filter_upwards [eventually_ge_atTop (max N (3*S)),eventually_ge_atTop (1:ℝ)]
    with R large rp U dom lo hi
  obtain ⟨big,start⟩ := max_le_iff.mp large
  obtain ⟨le,upper,lower⟩ := scale_bounds gp slack rp (hN R big) lo hi
  have posR := zero_lt_one.trans_le rp
  have lp : 0 < meso γ R := by unfold meso; positivity
  have ru := lp.trans_le le
  have goal := err dom.1 lp le (est _ dom (by linarith))
  refine (relative_convert lp le bp (by positivity) goal).trans ?_
  unfold K
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ pos.le
  linarith only [mul_le_mul_of_nonneg_right upper (mul_nonneg ap.le nn),
    mul_le_mul_of_nonneg_left lower bp.le]

end
end KiwiLean.R398.Arm.Transform
