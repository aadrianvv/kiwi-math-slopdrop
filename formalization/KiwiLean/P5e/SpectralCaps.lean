import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Thickening

/-! On a compact metric space a probability assigning the same mass to
every ball of a given radius is unique. This is the precise invariance
input needed for the law of centered Brownian exit from a ball. No
orthogonal-group integration or spectral theorem is required. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory Metric Set
open scoped ENNReal
noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def uniform (ρ : Measure X) : Prop := ∀ r > 0, ∀ x y, ρ (ball x r) = ρ (ball y r)

private def pairs (A : Set X) (r : ℝ) := {z : X × X | z.1 ∈ A ∧ z.2 ∈ ball z.1 r}

private theorem pairs_meas {A : Set X} (h : MeasurableSet A) (r : ℝ) :
    MeasurableSet (pairs A r) :=
  (h.preimage measurable_fst).inter
    (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)

omit [IsProbabilityMeasure μ] in
private theorem pairs_measure (x : X) (hν : uniform ν) {r : ℝ} (hr : 0 < r)
    {A : Set X} (h : MeasurableSet A) : μ.prod ν (pairs A r) = ν (ball x r) * μ A := by
  rw [Measure.prod_apply (pairs_meas h r),← lintegral_indicator_const h]
  refine lintegral_congr (fun z ↦ ?_)
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz]
    have he : Prod.mk z ⁻¹' pairs A r = ball z r := by ext y; simp [pairs,hz]
    rw [he,hν r hr z x]
  · have he : Prod.mk z ⁻¹' pairs A r = ∅ := by ext y; simp [pairs,hz]
    rw [indicator_of_notMem hz,he,measure_empty]

private theorem pairs_bound (x : X) (hμ : uniform μ) (hν : uniform ν)
    {A U : Set X} (ha : MeasurableSet A) (hu : MeasurableSet U)
    {r : ℝ} (hr : 0 < r) (h : ∀ a ∈ A, ball a r ⊆ U) :
    ν (ball x r) * μ A ≤ μ (ball x r) * ν U := by
  rw [← pairs_measure x hν hr ha,← pairs_measure x hμ hr hu,
    ← Measure.prod_swap (μ := μ) (ν := ν),Measure.map_apply measurable_swap (pairs_meas hu r)]
  exact measure_mono (fun z hz ↦ ⟨h z.1 hz.1 hz.2,mem_ball'.mpr (mem_ball.mp hz.2)⟩)

theorem same_ball (x : X) (hμ : uniform μ) (hν : uniform ν) {r : ℝ} (hr : 0 < r) :
    μ (ball x r) = ν (ball x r) := by
  have hh (a : X) (_ : a ∈ (univ : Set X)) := subset_univ (ball a r)
  apply le_antisymm
  · simpa only [measure_univ,mul_one] using
      pairs_bound x hν hμ MeasurableSet.univ MeasurableSet.univ hr hh
  · simpa only [measure_univ,mul_one] using
      pairs_bound x hμ hν MeasurableSet.univ MeasurableSet.univ hr hh

variable [CompactSpace X]

private theorem open_le (x : X) (hμ : uniform μ) (hν : uniform ν)
    (hp : ∀ r > 0, ν (ball x r) ≠ 0) {U : Set X} (hu : IsOpen U) : μ U ≤ ν U := by
  rw [hu.measure_eq_iSup_isCompact μ]
  refine iSup_le (fun A ↦ iSup_le (fun hA ↦ iSup_le (fun hc ↦ ?_)))
  obtain ⟨r,hr,he⟩ := hc.exists_cthickening_subset_open hu hA
  have hh := pairs_bound x hμ hν hc.measurableSet hu.measurableSet hr
    (fun a ha ↦ (ball_subset_closedBall.trans (closedBall_subset_cthickening ha r)).trans he)
  rw [same_ball x hμ hν hr] at hh
  exact (ENNReal.mul_le_mul_iff_right (hp r hr) (measure_ne_top ν _)).mp hh

theorem unique (x : X) (hμ : uniform μ) (hν : uniform ν) [ν.IsOpenPosMeasure] :
    μ = ν := by
  have hp (r : ℝ) (hr : 0 < r) : ν (ball x r) ≠ 0 := (measure_ball_pos ν x hr).ne'
  apply Measure.OuterRegular.ext_isOpen
  intro U hu
  refine le_antisymm (open_le x hμ hν hp hu) (open_le x hν hμ ?_ hu)
  exact fun r hr ↦ (same_ball x hμ hν hr).trans_ne (hp r hr)

#print axioms unique
end
end KiwiLean.P5e.Cone.Caps
