import KiwiLean.R404.ReservoirCoupling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Jordan's quantitative chord inequality supplies the small-frequency
quadratic gap from the same dominated phase-separation certificate. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter Complex
open scoped ENNReal Classical Real ProbabilityTheory

namespace KiwiLean.R404

theorem phase_chord_lower {x : ℝ} (hx : |x| ≤ Real.pi) :
    2/Real.pi * |x| ≤ ‖Complex.exp ((x : ℂ)*I) - 1‖ := by
  rw [mul_comm (x : ℂ), Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))]
  have h := Real.mul_abs_le_abs_sin (x := x/2) (by rwa [abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ)),div_le_div_iff_of_pos_right (by norm_num)])
  rw [abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ))] at h
  linarith only [h, show 2/Real.pi * |x| = 2*(2/Real.pi*(|x|/2)) by ring]

theorem phase_gap_quadratic_of_certificate {ν : Measure ℕ} {θ b C δ : ℝ}
    (hb : 0 ≤ b) (hC : 0 ≤ C)
    (H : PhaseCouplingCertificate ν θ b C δ) :
    ‖∫ k, latticePhase θ k ∂ν‖ ≤
      Real.exp (-(((2/Real.pi*b)^2)*δ/(4*(1+C)))) := by
  obtain ⟨γ,hγ,hfst,hsnd,hcut⟩ := H
  have : IsProbabilityMeasure γ := hγ
  rw [← hfst, integral_map measurable_fst.aemeasurable
    (measurable_of_countable (latticePhase θ)).aestronglyMeasurable]
  apply phase_gap_of_squared_separation measurable_fst measurable_snd θ hC (hfst ▸ hsnd)
  let A := phaseWindow θ b
  let a := (2/Real.pi*b)^2
  let g (ω : ℕ×ℕ) := ‖latticePhase θ ω.1 - latticePhase θ ω.2‖ ^ 2
  have hA : MeasurableSet A := (to_countable _).measurableSet
  have hG : Integrable g γ :=
    (integrable_const (4:ℝ)).mono'
      (measurable_of_countable g).aestronglyMeasurable (ae_of_all _ (fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h : ‖latticePhase θ ω.1 - latticePhase θ ω.2‖ ≤ 2 := by
          calc
            _ ≤ ‖latticePhase θ ω.1‖ + ‖latticePhase θ ω.2‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_latticePhase,norm_latticePhase]; norm_num
        exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by norm_num)))
  have ha : 0 ≤ a := sq_nonneg _
  have hlow ω (hw : ω ∈ A) : a ≤ g ω := by
    change b ≤ |θ * ((ω.1:ℝ)-(ω.2:ℝ))| ∧ |θ * ((ω.1:ℝ)-(ω.2:ℝ))| ≤ Real.pi at hw
    have H' := (mul_le_mul_of_nonneg_left hw.1 (by positivity : 0 ≤ 2/Real.pi)).trans
      (phase_chord_lower hw.2)
    unfold a g
    rw [norm_phase_dist_eq]
    exact pow_le_pow_left₀ (by positivity) H' 2
  calc
    _ ≤ a * γ.real A := mul_le_mul_of_nonneg_left hcut ha
    _ = ∫ ω in A, a ∂γ := by rw [setIntegral_const,smul_eq_mul,mul_comm]
    _ ≤ ∫ ω in A, g ω ∂γ :=
      integral_mono_ae (integrable_const _) hG.integrableOn
        ((ae_restrict_mem hA).mono hlow)
    _ ≤ ∫ ω, g ω ∂γ := setIntegral_le_integral hG (ae_of_all _ (fun _ => sq_nonneg _))

#print axioms phase_gap_quadratic_of_certificate
end KiwiLean.R404
