import KiwiLean.R406.FactorFirst
import KiwiLean.R406.FactorComplex
import KiwiLean.R406.FactorEstimates
import KiwiLean.R406.FirstSector

/-! Analytic and growth inputs for the rotated products. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

open OpenGap

namespace Continuant
variable {a d : ℝ} {g C J : ℂ → ℂ} {L : ℝ → ℝ}

theorem first_sector (p : OpenGap a) (big : Tendsto L atTop atTop)
    (main : ScaledIndicator L a 1 g) (factor : ScaledIndicator L a (2*d/weight a) C)
    (root : ∃ z, g z = 0) (og : OrderAtMost g (sectorOrder a))
    (dc : Differentiable ℂ C) (oc : OrderAtMost C (sectorOrder a)) (nc : ∃ z, C z ≠ 0)
    (dj : Differentiable ℂ J)
    (j : ∀ z, J z * C z = (g (rot a*z) * g (rot (-a)*z) - 1)^2) :
    FirstSector a d L g C J := by
  refine ⟨p,big,main,factor,dj,OrderAtMost.quotient p.order_pos.le dj dc nc oc ?_,root,j⟩
  have obj := (((og.rotate _ (norm_rot a)).mul (og.rotate _ (norm_rot (-a)))).sub
    OrderAtMost.one).square
  simpa only [j] using obj

theorem no_complex {κ : ℂ} (p : OpenGap a) (big : Tendsto L atTop atTop)
    (main : ScaledIndicator L a 1 g) (factor : ScaledIndicator L a (2*2/weight a) C)
    (root : ∃ z, g z = 0) (dg : Differentiable ℂ g) (og : OrderAtMost g (sectorOrder a))
    (dc : Differentiable ℂ C) (oc : OrderAtMost C (sectorOrder a))
    (sep : ∀ z, C z = 0 → g (rot a*z) ≠ g (rot (-a)*z))
    (fold : ∀ z, C (rot a*z) * C (rot (-a)*z) = quadratic κ (g z)^2) : False := by
  have nc : ∃ z, C z ≠ 0 := by
    obtain ⟨z,hz⟩ := root
    refine ⟨rot a*z,fun h => ?_⟩
    simpa [hz,h,quadratic] using fold z
  have inv : rot a * rot (-a) = 1 := by rw [←rot_add,add_neg_cancel,rot_zero]
  obtain ⟨J,dj,j⟩ := nonreal dg dc nc inv sep fold
  exact (first_sector (d:=2) p big main factor root og dc oc nc dj j).exclude_nonreal rfl

end Continuant
end KiwiLean.R406
