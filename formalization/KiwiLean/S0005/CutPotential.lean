import KiwiLean.S0005.CutTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Evolution of the truncated heat potential -/
noncomputable section
namespace KiwiLean.S0005.Cut
open MeasureTheory Real Set
set_option autoImplicit false

def pot (a b : ℝ) (z : ℂ) := ∫ u in a..b, heat u z

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ → Ω → ℂ}
  {a b d : ℝ}

theorem heat_joint [IsFiniteMeasure μ] (ha : 0 < a) (hd : 0 ≤ d)
    {X : Ω → ℂ} (m : Measurable X) :
    Integrable (fun z : ℝ × Ω => heat (z.1+d) (X z.2))
      ((volume.restrict (Ioc a b)).prod μ) := by
  refine Integrable.of_bound (show Measurable (fun z : ℝ × Ω => heat (z.1+d) (X z.2))
    by unfold heat; fun_prop).aestronglyMeasurable (1/a) ?_
  have h := (Measure.quasiMeasurePreserving_fst
    (μ := volume.restrict (Ioc a b)) (ν := μ)).ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [h] with z hz
  have l : a ≤ z.1+d := hz.1.le.trans (le_add_of_nonneg_right hd)
  have p := ha.trans_le l
  rw [Real.norm_of_nonneg (heat_pos p _).le]
  exact (heat_le p _).trans (one_div_le_one_div_of_le ha l)

theorem pot_int [IsFiniteMeasure μ] (ha : 0 < a) (hab : a ≤ b)
    {X : Ω → ℂ} (m : Measurable X) :
    Integrable (fun ω => pot a b (X ω)) μ := by
  simpa only [pot,intervalIntegral.integral_of_le hab,add_zero] using
    (heat_joint (μ:=μ) (b:=b) ha (le_refl 0) m).integral_prod_right

private theorem pot_swap [IsFiniteMeasure μ] (ha : 0 < a) (hab : a ≤ b) (hd : 0 ≤ d)
    {X : Ω → ℂ} (m : Measurable X) :
    ∫ ω, pot (a+d) (b+d) (X ω) ∂μ =
      ∫ u in Ioc a b, (∫ ω, heat (u+d) (X ω) ∂μ) := by
  simp_rw [pot,← intervalIntegral.integral_comp_add_right (fun u => heat u _) d,
    intervalIntegral.integral_of_le hab]
  exact (integral_integral_swap (heat_joint ha hd m)).symm

theorem pot_test [IsProbabilityMeasure μ] (h : Brownian μ W) (ha : 0 < a) (hab : a ≤ b)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) {A : Set Ω} (p : Past W s A) :
    ∫ ω in A, pot a b (W t ω) ∂μ = ∫ ω in A, pot (a+(t-s)) (b+(t-s)) (W s ω) ∂μ := by
  have e := pot_swap (μ:=μ.restrict A) ha hab (le_refl 0) (h.at_meas t)
  simp only [add_zero] at e
  rw [e,pot_swap ha hab (sub_nonneg.mpr hst.le) (h.at_meas s)]
  exact setIntegral_congr_fun measurableSet_Ioc fun u hu => heat_test h (ha.trans hu.1) hs hst ht p

#print axioms pot_test
end KiwiLean.S0005.Cut
