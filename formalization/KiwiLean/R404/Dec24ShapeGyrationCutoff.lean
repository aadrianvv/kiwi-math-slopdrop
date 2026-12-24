import KiwiLean.R404.Dec24ShapeGyrationIdentity
import KiwiLean.R404.Dec24ShapeGyrationPositive
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! K1613, §5. A bounded-coordinate cutoff gives a globally continuous
functional on finite measures, equal to true physical squared gyration
whenever the probability measure is supported in the corresponding ball. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology ProbabilityTheory

private def clipCoord {E : Type*} [TopologicalSpace E] {ι : Type*} [Fintype ι]
    (f : E→EuclideanSpace ℝ ι) (hf : Continuous f) (i : ι) (K : ℝ) (hK : 0≤K) :
    BoundedContinuousFunction E ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => max (-K) (min (f x i) K))
    (continuous_const.max (((PiLp.continuous_apply 2 _ i).comp hf).min continuous_const)) K
    (fun x => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩)

def gyrationCutoff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {ι : Type*} [Fintype ι] (f : E→EuclideanSpace ℝ ι) (hf : Continuous f)
    (K : ℝ) (hK : 0≤K) (μ : FiniteMeasure E) : ℝ :=
  ∑ i, ((∫ x, ((clipCoord f hf i K hK)^2) x ∂(μ:Measure E))-
    (∫ x, clipCoord f hf i K hK x ∂(μ:Measure E))^2)

theorem continuous_gyrationCutoff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ι : Type*} [Fintype ι]
    (f : E→EuclideanSpace ℝ ι) (hf : Continuous f) (K : ℝ) (hK : 0≤K) :
    Continuous (gyrationCutoff f hf K hK) := by
  unfold gyrationCutoff
  apply continuous_finsetSum
  intro i _
  exact (FiniteMeasure.continuous_integral_boundedContinuousFunction ((clipCoord f hf i K hK)^2)).sub
    ((FiniteMeasure.continuous_integral_boundedContinuousFunction (clipCoord f hf i K hK)).pow 2)

theorem gyrationCutoff_eq {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ι : Type*} [Fintype ι]
    (f : E→EuclideanSpace ℝ ι) (hf : Continuous f) (K : ℝ) (hK : 0≤K)
    (μ : FiniteMeasure E) [IsProbabilityMeasure (μ:Measure E)]
    (support : ∀ᵐ x ∂(μ:Measure E), ‖f x‖≤K) :
    gyrationCutoff f hf K hK μ=pairGyrationSq (μ:Measure E) f := by
  have mem (i : ι) : MemLp (fun x => f x i) 2 (μ:Measure E) := by
    apply MemLp.of_bound (((PiLp.continuous_apply 2 _ i).comp hf).measurable.aestronglyMeasurable) K
    exact support.mono fun x hx => (PiLp.norm_apply_le (f x) i).trans hx
  have aeq (i : ι) : (fun x => f x i) =ᵐ[(μ:Measure E)] (clipCoord f hf i K hK) := by
    filter_upwards [support] with x hx
    have hb := (PiLp.norm_apply_le (f x) i).trans hx
    rw [Real.norm_eq_abs] at hb
    have h := abs_le.mp hb
    change f x i = max (-K) (min (f x i) K)
    rw [min_eq_left h.2,max_eq_right h.1]
  rw [gyrationCutoff,pairGyrationSq,euclidean_pair_variance (μ:Measure E) mem]
  apply Finset.sum_congr rfl
  intro i _
  rw [←variance_eq_integral (mem i).aemeasurable,variance_congr (aeq i)]
  have cm : MemLp (clipCoord f hf i K hK) 2 (μ:Measure E) :=
    (mem i).ae_eq (aeq i)
  rw [variance_eq_sub cm]
  rfl

#print axioms continuous_gyrationCutoff
#print axioms gyrationCutoff_eq
end KiwiLean.R404.Shape
end
