import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Real.Pi.Bounds

/-! A bounded-density estimate for scalar fibers. The bound is uniform
over all measurable events whose sections along one independent standard
Gaussian coordinate have controlled diameter. -/
namespace KiwiLean.P4a
open Set ProbabilityTheory MeasureTheory Real
noncomputable section

theorem standard_interval {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 1).real (Icc a b) ≤ b-a := by
  have hpdf (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
    have hpi : 1 ≤ Real.sqrt (2*Real.pi) := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
    have he : exp (-(x^2)/2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    simpa [gaussianPDFReal] using
      (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hpi) (exp_pos (-(x^2)/2)).le).trans (by simpa using he : 1 * exp (-(x^2)/2) ≤ 1)
  rw [measureReal_def,gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg 0 1))]
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  calc
    _ ≤ ∫ _ in Icc a b, (1:ℝ) :=
      integral_mono (integrable_gaussianPDFReal _ _).restrict (integrable_const _) hpdf
    _ = _ := by
      rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul,mul_one]

theorem standard_diameter {S : Set ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hs : ∀ v ∈ S, ∀ w ∈ S, v ≤ w → w-v ≤ D) : (gaussianReal 0 1).real S ≤ D := by
  rcases S.eq_empty_or_nonempty with h|h
  · simpa [h] using hD
  have hu (x : ℝ) (hx : x ∈ S) : ∀ y ∈ S, y ≤ x + D := by
    intro y hy
    rcases le_total x y with hxy|hyx
    · linarith [hs x hx y hy hxy]
    · linarith
  obtain ⟨z,hz⟩ := h
  have hl : BddBelow S := ⟨z-D,fun x hx ↦ by linarith [hu x hx z hz]⟩
  have he (y : ℝ) (hy : y ∈ S) : y ≤ sInf S + D := by
    have : y-D ≤ sInf S := le_csInf ⟨z,hz⟩ fun x hx ↦ by linarith [hu x hx y hy]
    linarith
  have hm : S ⊆ Icc (sInf S) (sInf S + D) := fun y hy ↦ ⟨csInf_le hl hy,he y hy⟩
  exact (measureReal_mono hm).trans ((standard_interval (le_add_of_nonneg_right hD)).trans
    (by simp))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem independent_diameter {E : Type*} [MeasurableSpace E] {W : Ω → E} {V : Ω → ℝ}
    (hw : Measurable W) (hv : Measurable V) (hi : IndepFun W V P)
    (hV : P.map V = gaussianReal 0 1)
    {A : Set (E × ℝ)} (hA : MeasurableSet A) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ f : E, ∀ v w : ℝ, v ≤ w → (f,v) ∈ A → (f,w) ∈ A → w-v ≤ D) :
    P.real {ω | (W ω, V ω) ∈ A} ≤ D := by
  have : IsProbabilityMeasure (P.map W) := (Measure.isProbabilityMeasure_map_iff (μ := P) hw.aemeasurable).mpr inferInstance
  have hsec (f : E) : gaussianReal 0 1 (Prod.mk f ⁻¹' A) ≤ ENNReal.ofReal D := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 1) (Prod.mk f ⁻¹' A))]
    exact ENNReal.ofReal_le_ofReal (standard_diameter hD (fun v hv w hw h ↦ hd f v w h hv hw))
  change P.real ((fun ω ↦ (W ω, V ω)) ⁻¹' A) ≤ _
  rw [← map_measureReal_apply (hw.prodMk hv) hA,measureReal_def,
    hi.map_prod_eq_prod_map_map hw.aemeasurable hv.aemeasurable, hV, Measure.prod_apply hA]
  have h : (∫⁻ f, gaussianReal 0 1 (Prod.mk f ⁻¹' A) ∂P.map W) ≤ ENNReal.ofReal D := by
    exact (lintegral_mono (g := fun _ ↦ ENNReal.ofReal D) hsec).trans (by simp)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans (ENNReal.toReal_ofReal hD).le

#print axioms standard_diameter
#print axioms independent_diameter
end
end KiwiLean.P4a
