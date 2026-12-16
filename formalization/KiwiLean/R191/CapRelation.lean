import KiwiLean.R191.CapMeasurability
import KiwiLean.R191.IncidentMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! R191 §2: the concrete relation, its supporting wet set, and the
identification of the incidence degree with the volume of cap partners. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Real

namespace KiwiLean.R191
open IncidentMoments

/-- Dimension-only constant for the common-cap operator, without the threshold. -/
def capConstant (d : ℕ) : ℝ := 2 * d.factorial * (2 * π) ^ d

theorem capConstant_pos (d : ℕ) : 0 < capConstant d := by
  unfold capConstant
  positivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E} {t : ℝ}

/-- The real-valued kernel Rₜ for the common-cap relation. -/
def capRelation (K : Set E) (t : ℝ) : E × E → ℝ :=
  {p : E × E | p.2 ∈ capPartners μ K (ENNReal.ofReal t) p.1}.indicator 1

/-- The wet part W(t) as the union of all eligible caps. -/
def wetPart (K : Set E) (t : ℝ) : Set E :=
  {x | ∃ C ∈ smallCaps μ K (ENNReal.ofReal t), x ∈ C}

theorem measurable_capRelation (hK : IsClosed K) (t : ℝ) :
    Measurable (capRelation μ K t) :=
  measurable_const.indicator (isClosed_capPartners_graph μ hK _).measurableSet

theorem isClosed_wetPart (hK : IsClosed K) (t : ℝ) : IsClosed (wetPart μ K t) := by
  simpa [wetPart] using isClosed_commonCap μ hK (ENNReal.ofReal t) (fun _ : Unit => id)
    (fun _ => continuous_id)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem wetPart_subset (K : Set E) (t : ℝ) : wetPart μ K t ⊆ K := by
  rintro x ⟨C, hC, hx⟩
  exact smallCaps_subset hC hx

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem capRelation_bounds (K : Set E) (t : ℝ) (p : E × E) :
    capRelation μ K t p ∈ Icc (0 : ℝ) 1 := by
  by_cases hp : p.2 ∈ capPartners μ K (ENNReal.ofReal t) p.1 <;> simp [capRelation, hp]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem capRelation_supported (K : Set E) (t : ℝ) (x y : E)
    (hxy : capRelation μ K t (x,y) ≠ 0) : x ∈ wetPart μ K t ∧ y ∈ wetPart μ K t := by
  have hp : y ∈ capPartners μ K (ENNReal.ofReal t) x := by
    by_contra hn
    exact hxy (by simp [capRelation, hn])
  obtain ⟨C, hC, hx, hy⟩ := hp
  exact ⟨⟨C, hC, hx⟩, ⟨C, hC, hy⟩⟩

theorem degree_capRelation (hK : IsClosed K) (t : ℝ) (x : E) :
    degree (μ.restrict K) (capRelation μ K t) x =
      μ.real (capPartners μ K (ENNReal.ofReal t) x) := by
  let S := capPartners μ K (ENNReal.ofReal t) x
  have hS : MeasurableSet S := (isClosed_capPartners μ hK _ _).measurableSet
  have hsub : S ⊆ K := by
    rintro y ⟨C, hC, _, hy⟩
    exact smallCaps_subset hC hy
  have he (y : E) : capRelation μ K t (x,y) = S.indicator (1 : E → ℝ) y := by
    by_cases hy : y ∈ S <;> simp [capRelation, S] at hy ⊢ <;> simp [hy]
  unfold degree
  simp_rw [he]
  rw [integral_indicator_one hS, measureReal_restrict_apply hS, inter_eq_left.mpr hsub]

#print axioms degree_capRelation

end KiwiLean.R191
