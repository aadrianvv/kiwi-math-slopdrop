import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic
/-! Transfer ANY measurable nonnegative local observable, not just
a particular indicator, through an unnormalized rare-event marginal.
The constant is the L² norm of its explicit relative density upper bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal
theorem local_weighted_holder {X:Type*} [MeasurableSpace X] {μ ν:Measure X}
    (c:ℝ≥0∞) {w F:X→ℝ≥0∞} (mw:Measurable w) (mf:Measurable F)
    (dom:∀s:Set X,MeasurableSet s→ν s≤(∫⁻x in s,w x ∂μ)*c) :
    (∫⁻x,F x ∂ν)≤c*((∫⁻x,w x^(2:ℝ) ∂μ)^(1/(2:ℝ)))*((∫⁻x,F x^(2:ℝ) ∂μ)^(1/(2:ℝ))) := by
  have H:ν≤c • μ.withDensity w:=Measure.le_iff.2 (fun s ms=>by
    rw [Measure.smul_apply,withDensity_apply w ms,smul_eq_mul,mul_comm c];exact dom s ms)
  have hc:(2:ℝ).HolderConjugate 2:=by rw [Real.holderConjugate_iff];norm_num
  have cs:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc mw.aemeasurable mf.aemeasurable
  calc
    _ ≤ ∫⁻x,F x ∂c • μ.withDensity w := lintegral_mono' H (le_refl F)
    _ = c*∫⁻x,(w*F) x ∂μ := by rw [lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul μ mw mf,smul_eq_mul]
    _ ≤ _ := (mul_le_mul le_rfl cs (zero_le _) (zero_le _)).trans_eq (mul_assoc _ _ _).symm
#print axioms local_weighted_holder
end KiwiLean.R007.Gaussian
