import KiwiLean.R404.WeightedMomentExponential
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Analytic.Order

/-! A finite measure on the nonnegative axis with an exponential
moment is determined by its ordinary moments. This uses the checked
complex MGF derivatives, analytic identity on a half-plane, and
characteristic-function uniqueness. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Real BigOperators Topology

namespace KiwiLean.R404

private theorem iio_subset_integrableExpSet_interior (μ : Measure ℝ) {b : ℝ}
    (hSupport : ∀ᵐ x ∂μ, 0 ≤ x) (hExp : Integrable (fun x => Real.exp (b*x)) μ) :
    Iio b ⊆ interior (integrableExpSet id μ) := by
  apply interior_maximal _ isOpen_Iio
  intro t ht
  change Integrable (fun x : ℝ => Real.exp (t*x)) μ
  apply hExp.mono' (by fun_prop)
  filter_upwards [hSupport] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.le hx)

theorem measure_eq_of_moments_of_exp (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x) {b : ℝ} (hb : 0 < b)
    (hμExp : Integrable (fun x => Real.exp (b*x)) μ)
    (hνExp : Integrable (fun x => Real.exp (b*x)) ν)
    (hMom : ∀ n : ℕ, (∫ x, x^n ∂μ) = ∫ x, x^n ∂ν) :
    μ = ν := by
  let f := complexMGF id μ
  let g := complexMGF id ν
  let S : Set ℂ := Complex.reLm ⁻¹' Iio b
  have hμ' := iio_subset_integrableExpSet_interior μ hμ hμExp
  have hν' := iio_subset_integrableExpSet_interior ν hν hνExp
  have hf : AnalyticOnNhd ℂ f S := analyticOnNhd_complexMGF.mono (preimage_mono hμ')
  have hg : AnalyticOnNhd ℂ g S := analyticOnNhd_complexMGF.mono (preimage_mono hν')
  have h0 : (0:ℂ) ∈ S := by simpa [S] using hb
  have hf₀ := hf 0 h0
  have hg₀ := hg 0 h0
  have hD (n : ℕ) : iteratedDeriv n (f-g) 0 = 0 := by
    change iteratedDeriv n (fun z => f z-g z) 0 = 0
    rw [iteratedDeriv_fun_sub hf₀.contDiffAt hg₀.contDiffAt]
    have hP (ρ : Measure ℝ) (hr : Iio b ⊆ interior (integrableExpSet id ρ)) :
        iteratedDeriv n (complexMGF id ρ) (0:ℂ) = Complex.ofReal (∫ x : ℝ, (x^n:ℝ) ∂ρ) := by
      rw [iteratedDeriv_complexMGF (hr (show (0:ℂ).re ∈ Iio b by simpa using hb)) n]
      simp only [zero_mul,Complex.exp_zero,mul_one,id_eq,← Complex.ofReal_pow,integral_complex_ofReal]
    exact sub_eq_zero.mpr ((hP μ hμ').trans
      ((congrArg (fun x : ℝ => (x:ℂ)) (hMom n)).trans (hP ν hν').symm))
  have hTop : analyticOrderAt (f-g) (0:ℂ) = ⊤ := by
    apply le_antisymm le_top
    rw [← ENat.iSup_natCast]
    exact iSup_le fun n : ℕ => (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      (hf₀.sub hg₀)).mpr (fun i _ => hD i)
  have he : f =ᶠ[𝓝 (0:ℂ)] g := (analyticOrderAt_eq_top.mp hTop).mono
    fun _ hz => sub_eq_zero.mp hz
  have hConn : IsPreconnected S := ((convex_Iio b).linear_preimage Complex.reLm).isPreconnected
  have hStrip := hf.eqOn_of_preconnected_of_eventuallyEq hg hConn h0 he
  apply Measure.ext_of_charFun
  funext t
  have ht : (t:ℂ)*Complex.I ∈ S := by simp [S,Complex.mul_re,hb]
  have H := hStrip ht
  simpa only [f,g,complexMGF,id_eq,charFun_apply_real,Complex.ofReal_mul,
    mul_right_comm (t:ℂ) Complex.I] using H

theorem measure_eq_of_factorial_moments (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {C : ℝ} (hC : 0 < C) (hμ : FactorialMomentBudget μ C) (hν : FactorialMomentBudget ν C)
    (hEq : ∀ n : ℕ, (∫ x, x^n ∂μ) = ∫ x, x^n ∂ν) :
    μ = ν :=
  measure_eq_of_moments_of_exp μ ν hμ.nonnegative hν.nonnegative (factorialRate_pos hC)
    (hμ.integrable_exp hC) (hν.integrable_exp hC) hEq

#print axioms measure_eq_of_factorial_moments

end KiwiLean.R404

