import Mathlib.Analysis.SpecialFunctions.Exp
/-! A true positive stationary amplitude and vanishing survival exclude zero exponent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Filter Real
open scoped Topology
theorem matched_positive_of_vanish {F G:ℝ→ℝ}
    (H:∃θ C D:ℝ,0≤θ ∧ 0<C ∧ 0<D ∧
      Tendsto (fun t=>exp (θ*t)*F t) atTop (𝓝 C) ∧ Tendsto (fun t=>exp (θ*t)*G t) atTop (𝓝 D) ∧
      Tendsto (fun t=>F t/G t) atTop (𝓝 (C/D))) (zero:Tendsto G atTop (𝓝 0)) :
    ∃θ C D:ℝ,0<θ ∧ 0<C ∧ 0<D ∧
      Tendsto (fun t=>exp (θ*t)*F t) atTop (𝓝 C) ∧ Tendsto (fun t=>exp (θ*t)*G t) atTop (𝓝 D) ∧
      Tendsto (fun t=>F t/G t) atTop (𝓝 (C/D)) := by
  obtain ⟨θ,C,D,hθ,hC,hD,f,g,z⟩:=H
  refine ⟨θ,C,D,lt_of_le_of_ne hθ ?_,hC,hD,f,g,z⟩
  rintro rfl
  simp only [zero_mul,exp_zero,one_mul] at g
  exact hD.ne' (tendsto_nhds_unique g zero)
#print axioms matched_positive_of_vanish
end KiwiLean.R007.Gaussian
