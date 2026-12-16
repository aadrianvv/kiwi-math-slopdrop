module

public import KiwiLean.R191.IncidentMoments
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! R191 (4)–(6): dominate the common-cap integral by a nonnegative
extended-real kernel. This formulation allows infinite exceptional
boundary values in the majorant. -/

open MeasureTheory Set
open scoped ENNReal

namespace KiwiLean.R191.IncidentMoments

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem bilinearBound_of_lintegral_domination [IsFiniteMeasure μ]
    {R : X × X → ℝ} (measR : Measurable R)
    (bounds : ∀ z, R z ∈ Icc (0 : ℝ) 1)
    {G : X × X → ℝ≥0∞} (dom : ∀ᵐ z ∂μ.prod μ, ENNReal.ofReal (R z) ≤ G z)
    {A : ℝ} (nonnegA : 0 ≤ A)
    (majorant : ∀ f g : X → ℝ, MemLp f 2 μ → MemLp g 2 μ →
      (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      (∫⁻ z, ENNReal.ofReal (f z.1) * G z * ENNReal.ofReal (g z.2) ∂μ.prod μ) ≤
        ENNReal.ofReal (A * squareNorm μ f * squareNorm μ g)) :
    BilinearBound μ R A := by
  intro f g lf lg nf ng
  let u : X × X → ℝ := fun z => f z.1 * (R z * g z.2)
  have f1 : Integrable f μ := lf.integrable (by norm_num)
  have g1 : Integrable g μ := lg.integrable (by norm_num)
  have mu : AEStronglyMeasurable u (μ.prod μ) :=
    lf.aestronglyMeasurable.comp_fst.mul
      (measR.aestronglyMeasurable.mul lg.aestronglyMeasurable.comp_snd)
  have nu (z : X × X) : 0 ≤ u z :=
    mul_nonneg (nf _) (mul_nonneg (bounds z).1 (ng _))
  have iu : Integrable u (μ.prod μ) := by
    refine (f1.mul_prod g1).mono' mu (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (nu z)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (ng _) (bounds z).2) (nf _)
  have fubini : (∫ z, u z ∂μ.prod μ) =
      (∫ x, f x * (∫ y, R (x,y) * g y ∂μ) ∂μ) := by
    rw [integral_prod u iu]
    apply integral_congr_ae
    filter_upwards with x
    exact integral_const_mul (f x) (fun y => R (x,y) * g y)
  have rel : (∫⁻ z, ENNReal.ofReal (u z) ∂μ.prod μ) ≤
      ∫⁻ z, ENNReal.ofReal (f z.1) * G z * ENNReal.ofReal (g z.2) ∂μ.prod μ := by
    apply lintegral_mono_ae
    filter_upwards [dom] with z dz
    dsimp [u]
    rw [ENNReal.ofReal_mul (nf _), ENNReal.ofReal_mul (bounds z).1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dz zero_le) zero_le
  have rhs : 0 ≤ A * squareNorm μ f * squareNorm μ g :=
    mul_nonneg (mul_nonneg nonnegA (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  rw [← fubini]
  apply (ENNReal.ofReal_le_ofReal_iff rhs).1
  rw [ofReal_integral_eq_lintegral_ofReal iu (Filter.Eventually.of_forall nu)]
  exact rel.trans (majorant f g lf lg nf ng)

#print axioms bilinearBound_of_lintegral_domination

end KiwiLean.R191.IncidentMoments
