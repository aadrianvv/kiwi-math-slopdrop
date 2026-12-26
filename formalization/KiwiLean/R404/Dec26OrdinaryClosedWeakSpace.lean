import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-! Working in the Polish space of compact loop families does not require
the whole hyperspace of arbitrary closed families to be separable. A
closed embedding reflects weak laws, and weak limits of embedded
probabilities are supported on its image. This works for joint graph
records as well by using the product with the identity. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryWeakSpace
open Topology Set Filter MeasureTheory
open scoped ENNReal Topology
variable {E F : Type*} [MetricSpace E] [PseudoEMetricSpace F] [MeasurableSpace E]
    [MeasurableSpace F] [BorelSpace E] [BorelSpace F]
variable {f : E → F} (he : IsClosedEmbedding f)

include he

theorem reflect_weak {p : ℕ → ProbabilityMeasure E} {q : ProbabilityMeasure E}
    (conv : Tendsto (fun n => (p n).map f) atTop (𝓝 (q.map f))) :
    Tendsto p atTop (𝓝 q) := by
  apply MeasureTheory.tendsto_of_forall_isClosed_limsup_le'
  intro C hc
  have eq (m : ProbabilityMeasure E) : (m.map f).toMeasure (f '' C) = m.toMeasure C := by
    rw [ProbabilityMeasure.map_apply' _ he.continuous.measurable.aemeasurable
      (he.isClosedMap _ hc).measurableSet, he.injective.preimage_image]
  simpa only [eq] using ProbabilityMeasure.limsup_measure_closed_le_of_tendsto conv (he.isClosedMap _ hc)

theorem represented_limit {p : ℕ → ProbabilityMeasure E} {q : ProbabilityMeasure F}
    (conv : Tendsto (fun n => (p n).map f) atTop (𝓝 q)) :
    ∃ r : ProbabilityMeasure E, r.map f=q ∧ Tendsto p atTop (𝓝 r) := by
  let : Nonempty E := nonempty_of_isProbabilityMeasure (p 0).toMeasure
  let U := he.measurableEmbedding.invFun
  have meas : Measurable U := he.measurableEmbedding.measurable_invFun
  have closed := he.isClosed_range
  have zero (n : ℕ) : ((p n).map f).toMeasure (range f)ᶜ = 0 := by
    rw [ProbabilityMeasure.map_apply' _ he.continuous.measurable.aemeasurable closed.isOpen_compl.measurableSet]
    simp
  have full : ∀ᵐ y ∂q.toMeasure, y ∈ range f := by
    apply ae_iff.mpr
    change q.toMeasure (range f)ᶜ = 0
    have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto conv closed.isOpen_compl
    simp only [zero,liminf_const] at h
    exact nonpos_iff_eq_zero.mp h
  have back : (q.map U).map f=q := by
    apply Subtype.ext
    change (q.toMeasure.map U).map f=q.toMeasure
    rw [Measure.map_map he.continuous.measurable meas]
    calc
      _ = q.toMeasure.map id := Measure.map_congr (by
        filter_upwards [full] with y hy
        obtain ⟨x,rfl⟩ := hy
        exact congrArg f (he.measurableEmbedding.leftInverse_invFun x))
      _ = _ := Measure.map_id
  exact ⟨q.map U,back,reflect_weak he (back.symm ▸ conv)⟩

#print axioms reflect_weak
#print axioms represented_limit
end KiwiLean.R404.OrdinaryWeakSpace
end

