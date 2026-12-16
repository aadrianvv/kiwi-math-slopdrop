import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A mixture preserves the quadratic gap and hence a variance floor -/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace KiwiLean.R404

theorem norm_mixture_le_of_gap {z w : ℂ} {t g : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hg : 0 ≤ g) (hz : ‖z‖ ≤ 1-g) (hw : ‖w‖ ≤ 1) :
    ‖(1-t) • z + t • w‖ ≤ 1-g/2 := by
  have ht1 : 0 ≤ 1-t := by linarith
  calc
    _ ≤ ‖(1-t) • z‖ + ‖t • w‖ := norm_add_le _ _
    _ = (1-t)*‖z‖+t*‖w‖ := by rw [norm_smul,norm_smul,Real.norm_of_nonneg ht1,Real.norm_of_nonneg ht]
    _ ≤ (1-t)*(1-g)+t*1 := add_le_add (mul_le_mul_of_nonneg_left hz ht1)
      (mul_le_mul_of_nonneg_left hw ht)
    _ ≤ _ := by nlinarith only [mul_nonneg (show 0 ≤ 1/2-t by linarith) hg]

theorem secondMoment_lower_of_cosine_gap {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {u c : ℝ}
    (hu : u ≠ 0) (hX : Measurable X) (hX2 : Integrable (fun ω => X ω^2) μ)
    (gap : (∫ ω, Real.cos (u*X ω) ∂μ) ≤ 1-c*u^2) :
    2*c ≤ ∫ ω, X ω^2 ∂μ := by
  have hc : Integrable (fun ω => Real.cos (u*X ω)) μ := by
    refine (integrable_const (1:ℝ)).mono'
      (Real.continuous_cos.measurable.comp (measurable_const.mul hX)).aestronglyMeasurable ?_
    exact ae_of_all _ (fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hlo : (∫ ω, 1-(u^2/2)*(X ω^2) ∂μ) ≤ ∫ ω, Real.cos (u*X ω) ∂μ := by
    apply integral_mono ((integrable_const 1).sub (hX2.const_mul _)) hc
    intro ω
    change 1-(u^2/2)*(X ω^2) ≤ Real.cos (u*X ω)
    rw [show 1-(u^2/2)*(X ω^2) = 1-(u*X ω)^2/2 by ring]
    exact Real.one_sub_sq_div_two_le_cos
  rw [integral_sub (integrable_const _) (hX2.const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul] at hlo
  have hpos : 0 < u^2 := sq_pos_of_ne_zero hu
  by_contra! h
  have hh := mul_pos hpos (sub_pos.mpr h)
  nlinarith only [hlo.trans gap,hh]

#print axioms norm_mixture_le_of_gap
#print axioms secondMoment_lower_of_cosine_gap

end KiwiLean.R404
