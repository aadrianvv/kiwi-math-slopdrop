import KiwiLean.R405.ConeDensityLocal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace KiwiLean.R405
open MeasureTheory Set Filter Function intervalIntegral
open scoped Topology
noncomputable section

/-- Analytic orientation-preserving or reversing lifts of a degree-one map
traverse one original period. Change of variables works even if the lift has
critical points or the integrable metric has cone singularities. Therefore a
strictly expanding invariant density on an analytic oval cannot exist. -/
theorem expanding_periodic_density_impossible {ρ f df : ℝ→ℝ} {lam : ℝ}
    (hper : Periodic ρ 1)
    (_hI : IntervalIntegrable ρ volume 0 1)
    (hpos : 0 < ∫ t in (0:ℝ)..1, ρ t)
    (hlam : 1<lam)
    (hf : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f (df t) t)
    (hori : (f 1 = f 0+1 ∧ ∀ t∈Ioo (0:ℝ) 1, 0≤df t) ∨
             (f 1 = f 0-1 ∧ ∀ t∈Ioo (0:ℝ) 1, df t≤0))
    (hscale : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), ρ (f t)*|df t|=lam*ρ t) : False := by
  have hfc : ContinuousOn f (uIcc (0:ℝ) 1) := by simpa [uIcc_of_le zero_le_one] using hf
  have hdc : ∀ t∈Ioo (min (0:ℝ) 1) (max 0 1),HasDerivAt f (df t) t := by simpa using hd
  have hlength : (∫ t in (0:ℝ)..1, ρ (f t)*|df t|) = ∫ t in (0:ℝ)..1, ρ t := by
    rcases hori with ⟨hend,hsign⟩|⟨hend,hsign⟩
    · have hsign' : ∀ t∈Ioo (min (0:ℝ) 1) (max 0 1),0≤df t := by simpa using hsign
      calc
        _ = ∫ t in (0:ℝ)..1, ρ (f t)*df t := by
          apply intervalIntegral.integral_congr_ae_restrict
          rw [uIoc_of_le zero_le_one,← restrict_Ioo_eq_restrict_Ioc]
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [abs_of_nonneg (hsign t ht)]
        _ = ∫ t in f 0..f 1, ρ t := integral_comp_mul_deriv_of_deriv_nonneg hfc hdc hsign'
        _ = _ := by rw [hend]; simpa using hper.intervalIntegral_add_eq (f 0) 0
    · have hsign' : ∀ t∈Ioo (min (0:ℝ) 1) (max 0 1),df t≤0 := by simpa using hsign
      calc
        _ = ∫ t in (0:ℝ)..1, -(ρ (f t)*df t) := by
          apply intervalIntegral.integral_congr_ae_restrict
          rw [uIoc_of_le zero_le_one,← restrict_Ioo_eq_restrict_Ioc]
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [abs_of_nonpos (hsign t ht),mul_neg]
        _ = -(∫ t in (0:ℝ)..1, ρ (f t)*df t) := integral_neg
        _ = -(∫ t in f 0..f 1, ρ t) := by exact congrArg Neg.neg (integral_comp_mul_deriv_of_deriv_nonpos (g:=ρ) hfc hdc hsign')
        _ = _ := by
          rw [← integral_symm, hend]
          have E := hper.intervalIntegral_add_eq (f 0-1) 0
          simpa using E
  have hsc : (∫ t in (0:ℝ)..1, ρ (f t)*|df t|) = lam * (∫ t in (0:ℝ)..1, ρ t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le zero_le_one]
    exact hscale
  have hneq := mul_lt_mul_of_pos_right hlam hpos
  rw [one_mul,← hsc,hlength] at hneq
  exact lt_irrefl _ hneq

#print axioms expanding_periodic_density_impossible
end
end KiwiLean.R405
