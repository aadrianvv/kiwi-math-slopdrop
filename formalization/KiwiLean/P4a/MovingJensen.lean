import KiwiLean.P4a.MovingDensity
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Conditional Jensen on a restricted set of starting states. The empty
observation case is included. Each event need only be measurable up to
completion; the domination itself holds for arbitrary events. -/
namespace KiwiLean.P4a.Moving
open Filter MeasureTheory Measure Set
open scoped ENNReal symmDiff
noncomputable section

variable {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} {Z : Ω → E} {D : Set E}
    [IsFiniteMeasure μ]

lemma condition_le_one (hz : Measurable Z) (hl : P.map Z = μ) (A : Set Ω) :
    ∀ᵐ x ∂μ, density P Z μ A x ≤ 1 := by
  have he : traceLaw P Z A ≤ μ := (traceLaw_le hz).trans_eq hl
  filter_upwards [rnDeriv_le_one_of_le he] with x hx
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hx).trans_eq ENNReal.toReal_one

lemma condition_memLp (hz : Measurable Z) (hl : P.map Z = μ) (A : Set Ω) :
    MemLp (density P Z μ A) 2 μ := by
  refine (memLp_const (1:ℝ)).mono' density_meas.aestronglyMeasurable ?_
  filter_upwards [condition_le_one hz hl A] with x hx
  rwa [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ density P Z μ A x from ENNReal.toReal_nonneg)]

variable [IsFiniteMeasure P]

theorem terminal_sq (hz : Measurable Z) (hl : P.map Z = μ)
    (hd : MeasurableSet D) (A B : Set Ω) :
    (eLpNorm (fun x ↦ density P Z μ A x - density P Z μ B x) 2
      (μ.restrict D)).toReal^2 ≤ P.real (Z ⁻¹' D ∩ (A ∆ B)) := by
  let f (x : E) := density P Z μ A x - density P Z μ B x
  have hf : Measurable f := density_meas.sub density_meas
  have hc : P.map Z ≪ μ := by rw [hl]
  have he : (eLpNorm f 2 (μ.restrict D))^2 = ∫⁻ x in D, ‖f x‖ₑ ^ 2 ∂μ := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (μ := μ.restrict D) (p := 2)
      (by norm_num) hf.aestronglyMeasurable
  have hle : (∫⁻ x in D, ‖f x‖ₑ ^ 2 ∂μ) ≤ traceLaw P Z (A ∆ B) D := by
    refine le_trans (lintegral_mono_ae ?_) (setLIntegral_rnDeriv_le D)
    apply ae_restrict_of_ae
    filter_upwards [density_gap hz hc A B,condition_le_one hz hl (A ∆ B)] with x hx hx'
    have h : ‖f x‖ ≤ density P Z μ (A ∆ B) x := by rwa [Real.norm_eq_abs]
    have h' : ‖f x‖ ^ 2 ≤ density P Z μ (A ∆ B) x :=
      (pow_le_of_le_one (norm_nonneg _) (h.trans hx') (by decide : (2:ℕ) ≠ 0)).trans h
    rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal h').trans ENNReal.ofReal_toReal_le
  rw [← ENNReal.toReal_pow,he]
  refine ENNReal.toReal_mono (measure_ne_top P _) ?_
  rwa [traceLaw_apply hz hd] at hle

#print axioms condition_memLp
#print axioms terminal_sq
end
end KiwiLean.P4a.Moving
