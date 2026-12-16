module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Ring

@[expose] public section

/-! R191 (4): the actual nonnegative kernel factorization by Tonelli.
The Gram kernel is allowed to be infinite on exceptional boundary pairs. -/

open MeasureTheory
open scoped ENNReal

namespace KiwiLean.R191

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) (ν : Measure Y)

noncomputable def gramKernel (E : X × Y → ℝ≥0∞) (x : X × X) : ℝ≥0∞ :=
  ∫⁻ y, E (x.1,y) * E (x.2,y) ∂ν

noncomputable def positiveTransform (E : X × Y → ℝ≥0∞) (f : X → ℝ≥0∞)
    (y : Y) : ℝ≥0∞ :=
  ∫⁻ x, f x * E (x,y) ∂μ

theorem gram_kernel_tonelli [SFinite μ] [SFinite ν]
    {E : X × Y → ℝ≥0∞} (me : Measurable E)
    {f g : X → ℝ≥0∞} (mf : Measurable f) (mg : Measurable g) :
    (∫⁻ z, f z.1 * gramKernel ν E z * g z.2 ∂μ.prod μ) =
      ∫⁻ y, positiveTransform μ E f y * positiveTransform μ E g y ∂ν := by
  let G : (X × X) → Y → ℝ≥0∞ :=
    fun z y => (f z.1 * E (z.1,y)) * (g z.2 * E (z.2,y))
  have mh : Measurable (Function.uncurry G) := by
    have m1 : Measurable (fun z : (X × X) × Y => z.1.1) :=
      measurable_fst.comp measurable_fst
    have m2 : Measurable (fun z : (X × X) × Y => z.1.2) :=
      measurable_snd.comp measurable_fst
    exact ((mf.comp m1).mul (me.comp (m1.prodMk measurable_snd))).mul
      ((mg.comp m2).mul (me.comp (m2.prodMk measurable_snd)))
  calc
    _ = ∫⁻ z, ∫⁻ y, G z y ∂ν ∂μ.prod μ := by
      apply lintegral_congr
      intro z
      have mK : Measurable (fun y => E (z.1,y) * E (z.2,y)) :=
        (me.comp (measurable_const.prodMk measurable_id)).mul
          (me.comp (measurable_const.prodMk measurable_id))
      unfold gramKernel
      rw [← lintegral_const_mul _ mK,
        ← lintegral_mul_const (g z.2)
          (f := fun y => f z.1 * (E (z.1,y) * E (z.2,y))) (measurable_const.mul mK)]
      apply lintegral_congr
      intro y
      dsimp [G]
      ring
    _ = ∫⁻ y, ∫⁻ z, G z y ∂μ.prod μ ∂ν := lintegral_lintegral_swap mh.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      have m1 : Measurable (fun x => f x * E (x,y)) :=
        mf.mul (me.comp (measurable_id.prodMk measurable_const))
      have m2 : Measurable (fun x => g x * E (x,y)) :=
        mg.mul (me.comp (measurable_id.prodMk measurable_const))
      exact lintegral_prod_mul m1.aemeasurable m2.aemeasurable

#print axioms gram_kernel_tonelli

end KiwiLean.R191
