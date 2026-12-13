import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Sibling-only tests, without a measurability assumption on witnesses.
The parent test must persist for every admissible replacement of the
designated child. The product outer measure of a rectangle then gives
an exact independence bound, even for an arbitrary future event. -/
namespace KiwiLean.P5e
open MeasureTheory ProbabilityTheory
noncomputable section

structure Split {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (child : α → α) (other : α → β) where
  glue : β × α → α
  good : Set α
  full : μ good = 1
  child_meas : Measurable child
  other_meas : Measurable other
  glue_meas : Measurable glue
  child_law : μ.map child = μ
  fresh : IndepFun other child μ
  restore : ∀ᵐ x ∂μ, glue (other x,child x) = x

namespace Split
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} [IsProbabilityMeasure μ] {child : α → α} {other : α → β}
  (D : Split μ child other)

def forced (S : Set α) := {y : β | ∀ z ∈ D.good, D.glue (y,z) ∈ S}
def outside (S : Set α) := other ⁻¹' D.forced S

include D in
theorem pair_map : μ.map (fun x ↦ (other x,child x)) = (μ.map other).prod μ := by
  rw [D.fresh.map_prod_eq_prod_map_map D.other_meas.aemeasurable D.child_meas.aemeasurable,
    D.child_law]

theorem glue_map : ((μ.map other).prod μ).map D.glue = μ := by
  rw [← D.pair_map,Measure.map_map D.glue_meas (D.other_meas.prodMk D.child_meas)]
  exact (Measure.map_congr (show D.glue ∘ (fun x ↦ (other x,child x)) =ᵐ[μ] id from
    D.restore)).trans Measure.map_id

theorem forced_le (S : Set α) : μ.map other (D.forced S) ≤ μ S := by
  have hh : D.forced S ×ˢ D.good ⊆ D.glue ⁻¹' S := fun _ h ↦ h.1 _ h.2
  have he := (measure_mono hh (μ := (μ.map other).prod μ)).trans
    (Measure.le_map_apply D.glue_meas.aemeasurable S)
  rwa [Measure.prod_prod,D.full,mul_one,D.glue_map] at he

theorem outside_child (S W : Set α) :
    μ.real (D.outside S ∩ child ⁻¹' W) ≤ μ.real S * μ.real W := by
  have he := Measure.le_map_apply (μ := μ) (D.other_meas.prodMk D.child_meas).aemeasurable
    (D.forced S ×ˢ W)
  rw [D.pair_map,Measure.prod_prod] at he
  rw [measureReal_def,measureReal_def,measureReal_def,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _))
    (he.trans (mul_le_mul_of_nonneg_right (D.forced_le S) bot_le))

include D in
theorem child_le (W : Set α) : μ.real (child ⁻¹' W) ≤ μ.real W := by
  have he := Measure.le_map_apply (μ := μ) D.child_meas.aemeasurable W
  rw [D.child_law] at he
  exact ENNReal.toReal_mono (measure_ne_top μ _) he

end Split
#print axioms Split.outside_child
end
end KiwiLean.P5e