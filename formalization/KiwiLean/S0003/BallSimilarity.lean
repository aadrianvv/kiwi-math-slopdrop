import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic
/-! Genuine physical similarity: the normalized Brownian energy of F transforms
by exactly the (d-2) power, not merely an order bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
open scoped ContDiff
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

def pullToUnit (F:H→ℝ) (a:H) (ρ:ℝ) (z:H):ℝ:=F (a+ρ • z)

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
theorem pullToUnit_smooth (F:H→ℝ) (sm:ContDiff ℝ ∞ F) (a:H) (ρ:ℝ):
    ContDiff ℝ ∞ (pullToUnit F a ρ) := sm.comp (contDiff_const.add (contDiff_const.smul contDiff_id))

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
theorem pullToUnit_compact (F:H→ℝ) (hc:HasCompactSupport F) (a:H) {ρ:ℝ} (rp:0<ρ):
    HasCompactSupport (pullToUnit F a ρ) := by
  let e:H≃ₜH := (Homeomorph.smul (Units.mk0 ρ rp.ne')).trans (Homeomorph.addLeft a)
  exact hc.comp_homeomorph e

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
theorem pullToUnit_deriv (F:H→ℝ) (zz:Differentiable ℝ F) (a:H) (ρ:ℝ) (z:H):
    fderiv ℝ (pullToUnit F a ρ) z=ρ • fderiv ℝ F (a+ρ • z) := by
  have h:=((zz (a+ρ • z)).hasFDerivAt).comp z (((hasFDerivAt_id z).const_smul ρ).const_add a)
  simp only [Pi.smul_apply,id_eq] at h
  change fderiv ℝ (F ∘ fun x:H=>a+ρ • x) z=_
  rw [h.fderiv]
  ext v
  simp

theorem physical_energy_rescale (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ)
    (dim:Module.finrank ℝ H=β+2) (F:H→ℝ) (zz:Differentiable ℝ F) (a:H) {ρ:ℝ} (rp:0<ρ) :
    (∫x,‖fderiv ℝ F x‖^2 ∂μ)=ρ^β*(∫z,‖fderiv ℝ (pullToUnit F a ρ) z‖^2 ∂μ) := by
  have eq (z:H):‖fderiv ℝ (pullToUnit F a ρ) z‖^2=ρ^2*‖fderiv ℝ F (a+ρ • z)‖^2:=by
    rw [pullToUnit_deriv F zz a ρ z,norm_smul,Real.norm_eq_abs,abs_of_pos rp,mul_pow]
  simp_rw [eq]
  rw [integral_const_mul,μ.integral_comp_smul_of_nonneg (fun x:H=>‖fderiv ℝ F (a+x)‖^2) ρ (hR:=rp.le),
    integral_add_left_eq_self (fun x:H=>‖fderiv ℝ F x‖^2) a,smul_eq_mul,dim,pow_add]
  field_simp

#print axioms pullToUnit_compact
#print axioms physical_energy_rescale
end KiwiLean.S0003
