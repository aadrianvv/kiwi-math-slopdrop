import KiwiLean.R406.FactorMinimal

/-! Elementary order estimates for factors at the origin and changes of scale. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology


namespace OrderAtMost

theorem scalar (b : ℂ) {ρ : ℝ} : OrderAtMost (fun _ => b) ρ := by
  intro c _
  refine ⟨‖b‖+1,by positivity,fun z => ?_⟩
  have a : ‖b‖+1 ≤ (‖b‖+1)*(1+‖z‖^c) :=
    le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  linarith [Real.add_one_le_exp ((‖b‖+1)*(1+‖z‖^c))]

theorem powers {ρ : ℝ} {f : ℂ → ℂ} (o : OrderAtMost f ρ) (n : ℕ) :
    OrderAtMost (fun z => f z^n) ρ := by
  induction n with
  | zero => simpa only [pow_zero] using (one (ρ:=ρ))
  | succ n ih => simpa only [pow_succ] using ih.mul o

theorem base {ρ : ℝ} (p : 0 ≤ ρ) : OrderAtMost (fun z => z) ρ := by
  intro c hc
  have cp := p.trans_lt hc
  refine ⟨1/c,by positivity,fun z => ?_⟩
  by_cases hz : z = 0
  · rw [hz,norm_zero];exact (Real.exp_pos _).le
  have zp := norm_pos_iff.mpr hz
  rw [←Real.log_le_iff_le_exp zp,one_div,←div_eq_inv_mul,le_div_iff₀ cp]
  have e := Real.add_one_le_exp (Real.log ‖z‖ * c)
  rw [Real.rpow_def_of_pos zp]
  linarith

end OrderAtMost
end KiwiLean.R406
