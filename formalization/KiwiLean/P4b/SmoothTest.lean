import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A bounded function with bounded first derivatives, formulated along curves. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory
noncomputable section

variable {ι : Type*} [Fintype ι]

structure Smooth (f : (ι → ℝ) → ℝ) (g : ι → (ι → ℝ) → ℝ) (C : ℝ) : Prop where
  cont : Continuous f
  cont' : ∀ i, Continuous (g i)
  bdd : ∀ x, |f x| ≤ C
  bdd' : ∀ i x, |g i x| ≤ C
  diff : ∀ (u : ℝ → ι → ℝ) (v : ι → ℝ) (t : ℝ),
    (∀ i, HasDerivAt (fun s ↦ u s i) (v i) t) →
    HasDerivAt (fun s ↦ f (u s)) (∑ i, v i * g i (u t)) t

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f : (ι → ℝ) → ℝ} {g : ι → (ι → ℝ) → ℝ} {C : ℝ}

lemma Smooth.int [IsFiniteMeasure μ] (h : Smooth f g C) {X : E → ι → ℝ} (hX : Measurable X) :
    Integrable (fun x ↦ f (X x)) μ := by
  refine Integrable.mono' (integrable_const C) (h.cont.measurable.comp hX).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact h.bdd _

lemma Smooth.mul (h : Smooth f g C) {X : E → ι → ℝ} (hX : Measurable X)
    {Y : E → ℝ} (hY : Integrable Y μ) :
    Integrable (fun x ↦ Y x * f (X x)) μ := by
  refine hY.mul_bdd (c := C) (h.cont.measurable.comp hX).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact h.bdd _

lemma Smooth.mul' (h : Smooth f g C) {X : E → ι → ℝ} (hX : Measurable X)
    {Y : E → ℝ} (hY : Integrable Y μ) (i : ι) :
    Integrable (fun x ↦ Y x * g i (X x)) μ := by
  refine hY.mul_bdd (c := C) ((h.cont' i).measurable.comp hX).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact h.bdd' i _

end
end KiwiLean.P4b.Gauss
