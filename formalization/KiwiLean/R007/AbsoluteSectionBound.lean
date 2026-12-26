import KiwiLean.R007.LocalResampling
/-! Resampling prices an unnormalized integrand against an arbitrary
external nonnegative baseline, including a zero-mass baseline. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open MeasureTheory Set Real
open scoped ENNReal
theorem absolute_section_bound {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ:Measure X} {ν:Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A:Set (X×Y)} {G:Set X} {B:X→Set (X×Y)} {M:X→ℝ} {a:ℝ}
    (gp:(0:ℝ)<μ.real G) (replace:∀x x' y,(x,y)∈A→x'∈G→(x',y)∈B x)
    (price:∀x,(μ.prod ν).real (B x)≤M x*a) (x:X):
    ν.real (Prod.mk x ⁻¹' A)≤(1/μ.real G)*(M x*a) := by
  have sub:G ×ˢ (Prod.mk x ⁻¹' A) ⊆ B x := by
    rintro ⟨x',y⟩ h;exact replace _ _ _ h.2 h.1
  have H := (measureReal_mono sub (measure_ne_top (μ.prod ν) _)).trans (price x)
  rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul] at H
  change μ.real G*ν.real (Prod.mk x ⁻¹' A)≤_ at H
  exact ((le_div_iff₀ gp).mpr (by simpa only [mul_comm] using H)).trans_eq (by ring)
#print axioms absolute_section_bound
end KiwiLean.R007.Gaussian
