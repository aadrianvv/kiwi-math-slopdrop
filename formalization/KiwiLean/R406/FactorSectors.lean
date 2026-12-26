import KiwiLean.R406.FactorExclude
import KiwiLean.R406.SecondSector

/-! A folded factorization and sector estimates supply both entire continuants and all identities for the angular exclusion argument. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

open OpenGap

namespace Continuant
variable {a : ℝ} {g C : ℂ → ℂ} {L : ℝ → ℝ}

theorem second_sector (p : OpenGap a) (big : Tendsto L atTop atTop)
    (main : ScaledIndicator L a 1 g) (factor : ScaledIndicator L a (2*1/weight a) C)
    (root : ∃ z, g z = 0) (dg : Differentiable ℂ g) (og : OrderAtMost g (sectorOrder a))
    (dc : Differentiable ℂ C) (oc : OrderAtMost C (sectorOrder a))
    (fold : ∀ z, C (rot a*z) * C (rot (-a)*z) = (1 - g z)^2)
    (bar : ∃ B, Barrier L (gap a) (Real.pi+a) B) :
    ∃ J A, SecondSector a L g C J A := by
  obtain ⟨w,hw⟩ := root
  have nc : ∃ z, C z ≠ 0 := by
    refine ⟨rot a*w,fun h => ?_⟩
    simpa [hw,h] using fold w
  have ng : ∃ z, g z ≠ 1 := ⟨w, by simp [hw]⟩
  have inv : rot a * rot (-a) = 1 := by rw [←rot_add,add_neg_cancel,rot_zero]
  obtain ⟨J,dj,j⟩ := first dg dc nc inv fold
  obtain ⟨A,da,b⟩ := second dg dc ng inv fold
  refine ⟨J,A,first_sector p big main factor ⟨w,hw⟩ og dc oc nc dj j,bar,da,?_,
    iterate dg dj da ng inv fold j b,b⟩
  have P := og.rotate (rot a ^ 2) (by simp)
  have Q := og.rotate (rot (-a) ^ 2) (by simp)
  refine OrderAtMost.quotient (g := fun z => 1 - g z) p.order_pos.le da (by fun_prop)
    ⟨w,by simp [hw]⟩ (OrderAtMost.one.sub og) ?_
  have o := ((((og.mul P).mul Q).sub P).sub Q).add OrderAtMost.one
  have eq (z : ℂ) : A z * (1 - g z) = _ := (mul_comm _ _).trans (b z)
  simpa only [eq] using o

#print axioms second_sector
#print axioms no_complex
end Continuant
end KiwiLean.R406
