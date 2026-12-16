import KiwiLean.R191.Macbeath
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! # A positive-mass symmetric core, uniform in the convex body

Averaging over centers counts pairs by their midpoint. Consequently a
dimension-only fraction of the body consists of centers with a symmetric
Macbeath region of at least the same relative volume. The estimate applies
equally to the whole body and to every compact convex patch cut out of it.
-/
set_option autoImplicit false

open MeasureTheory Set Module
open scoped ENNReal

noncomputable section
namespace KiwiLean.R191

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem homothety_mem_convex {C : Set E} (hc : Convex ℝ C)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    AffineMap.homothety x r y ∈ C := by
  rw [AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module]
  exact hc hx hy (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)

theorem macbeath_center_section {C : Set E} {x : E} (hx : x ∈ C) :
    {y | x ∈ macbeath C y} = (AffineMap.homothety x (1/2 : ℝ)) '' C := by
  ext y
  constructor
  · intro h
    refine ⟨y+y-x,h.2,?_⟩
    rw [AffineMap.homothety_apply,vsub_eq_sub,vadd_eq_add]
    module
  · rintro ⟨z,hz,rfl⟩
    refine ⟨hx,?_⟩
    rw [AffineMap.homothety_apply,vsub_eq_sub,vadd_eq_add,
        show (1/2 : ℝ) • (z-x) + x + ((1/2 : ℝ) • (z-x) + x) - x = z by module]
    exact hz

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {C : Set E}

theorem measureReal_homothety_image (x : E) {r : ℝ} (hr : 0 ≤ r) (S : Set E) :
    μ.real ((AffineMap.homothety x r) '' S) = r ^ finrank ℝ E * μ.real S := by
  unfold Measure.real
  rw [Measure.addHaar_image_homothety, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (abs_nonneg _),abs_of_nonneg (pow_nonneg hr _)]

theorem measurable_macbeath_mass (hC : IsClosed C) :
    Measurable (fun y => μ (macbeath C y)) :=
  measurable_measure_prodMk_left (isClosed_macbeath_graph hC).measurableSet

/-- Fubini identity for the volume of the symmetric region around a random center. -/
theorem integral_macbeath_mass (hC : IsCompact C) (hc : Convex ℝ C) :
    ∫ y in C, μ.real (macbeath C y) ∂μ = (1/2 : ℝ)^finrank ℝ E * μ.real C ^ 2 := by
  let S := {p : E × E | p.2 ∈ macbeath C p.1}
  have hm : MeasurableSet S := (isClosed_macbeath_graph hC.isClosed).measurableSet
  have hleft : ((μ.restrict C).prod (μ.restrict C)) S =
      ∫⁻ y in C, μ (macbeath C y) ∂μ := by
    rw [Measure.prod_apply hm]
    apply lintegral_congr
    intro y
    change μ.restrict C (macbeath C y) = _
    rw [Measure.restrict_apply (isClosed_macbeath hC.isClosed y).measurableSet,
        inter_eq_left.mpr (fun _ hx => hx.1)]
  have hright : ((μ.restrict C).prod (μ.restrict C)) S =
      ∫⁻ _ in C, ENNReal.ofReal ((1/2 : ℝ)^finrank ℝ E) * μ C ∂μ := by
    rw [Measure.prod_apply_symm hm]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hC.measurableSet] with x hx
    have hsub : {y | x ∈ macbeath C y} ⊆ C := by
      rw [macbeath_center_section hx]
      rintro _ ⟨z,hz,rfl⟩
      exact homothety_mem_convex hc hx hz (by constructor <;> norm_num)
    change μ.restrict C ((fun y => (y,x)) ⁻¹' S) = _
    have hmxy : MeasurableSet ((fun y => (y,x)) ⁻¹' S) := hm.preimage (measurable_id.prodMk measurable_const)
    rw [Measure.restrict_apply hmxy]
    change μ ({y | x ∈ macbeath C y} ∩ C) = _
    rw [inter_eq_left.mpr hsub, macbeath_center_section hx, Measure.addHaar_image_homothety,
        abs_of_nonneg (by positivity)]
  unfold Measure.real
  rw [integral_toReal (measurable_macbeath_mass μ hC.isClosed).aemeasurable
      (.of_forall fun y => (isCompact_macbeath hC y).measure_lt_top),
      ← hleft, hright, lintegral_const, Measure.restrict_apply_univ, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), sq, mul_assoc]

/-- A fixed fraction of both the centers and the mass about each good center. -/
def coreFraction (d : ℕ) : ℝ := (1/2 : ℝ)^d / 2

theorem coreFraction_pos (d : ℕ) : 0 < coreFraction d := by
  unfold coreFraction
  positivity

def symCore (C : Set E) : Set E :=
  {y | y ∈ C ∧ coreFraction (finrank ℝ E) * μ.real C ≤ μ.real (macbeath C y)}

theorem measurableSet_symCore (hC : IsClosed C) : MeasurableSet (symCore μ C) :=
  hC.measurableSet.inter
    (measurableSet_le measurable_const (measurable_macbeath_mass μ hC).ennreal_toReal)

theorem measureReal_symCore_ge (hC : IsCompact C) (hc : Convex ℝ C) :
    coreFraction (finrank ℝ E) * μ.real C ≤ μ.real (symCore μ C) := by
  let c := coreFraction (finrank ℝ E)
  let A := symCore μ C
  have hA : MeasurableSet A := measurableSet_symCore μ hC.isClosed
  have hsub : A ⊆ C := fun _ h => h.1
  have hvol : 0 ≤ μ.real C := measureReal_nonneg
  rcases hvol.eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact measureReal_nonneg
  have hmass (y : E) : μ.real (macbeath C y) ≤ μ.real C :=
    measureReal_mono (fun _ hw => hw.1) hC.measure_ne_top
  let : IsFiniteMeasure (μ.restrict C) := isFiniteMeasure_restrict.mpr hC.measure_ne_top
  have hI : IntegrableOn (fun y => μ.real (macbeath C y)) C μ :=
    (integrable_const (μ.real C)).mono'
      (measurable_macbeath_mass μ hC.isClosed).ennreal_toReal.aestronglyMeasurable
      (.of_forall fun y => by
        rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
        exact hmass y)
  have hcI := integrable_const (μ := μ.restrict C) (c * μ.real C)
  have hAI := (integrable_const (μ := μ.restrict C) (μ.real C)).indicator hA
  have hbound : (∫ y in C, μ.real (macbeath C y) ∂μ) ≤
      ∫ y in C, (c * μ.real C + A.indicator (fun _ => μ.real C) y) ∂μ := by
    apply setIntegral_mono_on hI (hcI.add hAI) hC.measurableSet
    intro y hy
    rw [Pi.add_apply]
    by_cases hmem : y ∈ A
    · rw [indicator_of_mem hmem]
      exact (hmass y).trans (le_add_of_nonneg_left (mul_nonneg (coreFraction_pos _).le hvol))
    · rw [indicator_of_notMem hmem,add_zero]
      exact le_of_not_ge fun hge => hmem ⟨hy,hge⟩
  rw [integral_macbeath_mass μ hC hc, integral_add hcI hAI, integral_const, integral_indicator hA,
    setIntegral_const, measureReal_restrict_apply hA, inter_eq_left.mpr hsub,
    measureReal_restrict_apply_univ, smul_eq_mul, smul_eq_mul] at hbound
  apply le_of_mul_le_mul_right _ h
  unfold c coreFraction at *
  change _ ≤ μ.real A * _
  nlinarith only [hbound]

end KiwiLean.R191
end
