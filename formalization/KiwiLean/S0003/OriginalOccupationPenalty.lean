import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
/-! Multiplication by the physical open-set occupation potential is priced by
the actual squared L² norm restricted to that set, and its zero space consists
of exactly the functions vanishing there almost everywhere. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace
variable {X:Type*} [MeasurableSpace X] (ν:Measure X) (U:Set X)

def originalOccupationRestrict : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 (ν.restrict U) :=
  Lp.LpToLpOfMeasureLeSMul (c:=1) ENNReal.one_ne_top
    (by simpa only [one_smul] using (Measure.restrict_le_self : ν.restrict U≤ν))

theorem originalOccupationRestrict_ae (f:Lp ℝ 2 ν) :
    ⇑(originalOccupationRestrict ν U f) =ᵐ[ν.restrict U] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ f

theorem physical_occupation_quadratic (f:Lp ℝ 2 ν) :
    ‖originalOccupationRestrict ν U f‖^2=∫x in U,(f x)^2 ∂ν := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [originalOccupationRestrict_ae ν U f] with x hx
  simp only [Real.inner_apply,hx,pow_two]

theorem physical_penalty_continuous : Continuous (fun f:Lp ℝ 2 ν=>∫x in U,(f x)^2 ∂ν) := by
  simp_rw [←physical_occupation_quadratic]
  exact (originalOccupationRestrict ν U).continuous.norm.pow 2

theorem physical_penalty_zero_iff (meas:MeasurableSet U) (f:Lp ℝ 2 ν) :
    (∫x in U,(f x)^2 ∂ν)=0 ↔ ∀ᵐx ∂ν,x∈U→f x=0 := by
  rw [←physical_occupation_quadratic,sq_eq_zero_iff,norm_eq_zero,Lp.eq_zero_iff_ae_eq_zero,
    ←ae_restrict_iff' meas]
  constructor
  · intro h
    filter_upwards [h,originalOccupationRestrict_ae ν U f] with x hx ex
    exact ex ▸ hx
  · intro h
    filter_upwards [h,originalOccupationRestrict_ae ν U f] with x hx ex
    exact ex.trans hx

#print axioms physical_occupation_quadratic
#print axioms physical_penalty_continuous
#print axioms physical_penalty_zero_iff
end KiwiLean.S0003

