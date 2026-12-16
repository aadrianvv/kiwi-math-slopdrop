import KiwiLean.R412.Interpolation
import KiwiLean.R412.ObservedRanges
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# R412: the integrated point load of a finite label family

The one-unit neighborhood test dominates membership in each
interpolated image. Integration over an arbitrary measurable piece
then gives the simultaneous estimate for all labels on that piece.
-/

set_option autoImplicit false
open MeasureTheory Measure Metric
open scoped ENNReal Classical
noncomputable section

namespace KiwiLean.R412.Adaptive
open Threshold Finset

variable {X Y I : Type*} [MeasurableSpace Y] {L : ℝ} {A : Family I X}

theorem weighted_piece (μ : Measure Y) [IsFiniteMeasure μ] {S : I → Set Y}
    (hs : ∀ i, MeasurableSet (S i)) {T : Set Y} (ht : MeasurableSet T)
    (hw : ∀ y, ∑ i ∈ A.labels with y ∈ S i, A.mass i ≤ L) :
    ∑ i ∈ A.labels, A.mass i * μ.real (S i ∩ T) ≤ L * μ.real T := by
  let f (i : I) := (S i ∩ T).indicator fun _ => A.mass i
  have hf (i : I) (_ : i ∈ A.labels) : Integrable (f i) μ :=
    (integrable_const _).indicator ((hs i).inter ht)
  let g := T.indicator fun _ => L
  have hg : Integrable g μ := (integrable_const _).indicator ht
  have he (y : Y) : ∑ i ∈ A.labels, f i y ≤ g y := by
    by_cases hy : y ∈ T
    · simpa [f,g,Set.indicator,hy,sum_filter] using hw y
    · simp [f,g,hy]
  have hi := integral_mono (integrable_finsetSum A.labels hf) hg he
  rw [integral_finsetSum A.labels hf,show g = T.indicator (fun _ => L) from rfl,
    integral_indicator_const L ht,smul_eq_mul,mul_comm] at hi
  refine le_trans (le_of_eq ?_) hi
  apply sum_congr rfl
  intro i _
  unfold f
  rw [integral_indicator_const _ ((hs i).inter ht),smul_eq_mul,mul_comm]

namespace Interpolation

variable [MetricSpace Y] [BorelSpace Y] {G : SimpleGraph X} (F : Interpolation G Y)

omit [MeasurableSpace Y] [BorelSpace Y] in
def window (A : Family I X) (L : ℝ) :=
  ∀ y : Y, ∑ i ∈ A.labels with ∃ x ∈ A.points i, dist (F.send x) y ≤ 1, A.mass i ≤ L

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem point_load (h : F.window A L) (y : Y) :
    ∑ i ∈ A.labels with y ∈ F.occupied (A.points i), A.mass i ≤ L := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (h y)
  · intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,F.near (mem_filter.mp hi).2⟩
  · exact fun _ hi _ => A.nonnegative _ (mem_filter.mp hi).1

variable [Fintype X]

include F in
theorem finite_length : IsFiniteMeasure (hausdorffMeasure 1 : Measure Y) :=
  ⟨F.total_length.trans_lt ENNReal.ofReal_lt_top⟩

theorem length_budget (h : F.window A L) {T : Set Y} (ht : MeasurableSet T) :
    ∑ i ∈ A.labels, A.mass i * (hausdorffMeasure 1).real (F.occupied (A.points i) ∩ T) ≤
      L * (hausdorffMeasure 1).real T := by
  have := F.finite_length
  exact weighted_piece _ (fun i => (F.compact _).measurableSet) ht (F.point_load h)

end Interpolation

end KiwiLean.R412.Adaptive
