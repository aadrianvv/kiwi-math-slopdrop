import KiwiLean.R404.Dec23UnmarkedAreaObservable
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-! A moving component is seen only through its unweighted Hausdorff support. Its occupation is tested against the *single aggregate critical area measure*. An open collar of width e can be softened between e and 2e, so no regular-level/atomlessness assumption about this random support is required. -/
noncomputable section
namespace KiwiLean.R404.UnmarkedArea
open Set Filter MeasureTheory Metric TopologicalSpace
open scoped BoundedContinuousFunction NNReal ENNReal Topology
variable {X I : Type*} [MetricSpace X]

def nearCollar {e:ℝ} (ep:0<e) (C:NonemptyCompacts X) : X→ᵇℝ≥0:=
  (thickenedIndicator ep (Iic e)).compContinuous ⟨fun x=>infDist x C,
    (lipschitz_infDist_pt (C:Set X)).continuous⟩

theorem nearCollar_le_one {e:ℝ}(ep:0<e)(C:NonemptyCompacts X)(x:X):nearCollar ep C x≤1:=
  thickenedIndicator_le_one ep _ _

theorem nearCollar_full {e:ℝ}(ep:0<e){C:NonemptyCompacts X}{x y:X}(hy:y∈C)
    (close:dist x y≤e):nearCollar ep C x=1:=
  thickenedIndicator_one ep _ ((infDist_le_dist_of_mem hy).trans close)

theorem nearCollar_zero {e:ℝ}(ep:0<e){C:NonemptyCompacts X}{x:X}
    (far:2*e≤ infDist x C):nearCollar ep C x=0:=by
  apply thickenedIndicator_zero ep (Iic e)
  rintro h
  obtain ⟨t,tlo,d⟩:=mem_thickening_iff.mp h
  change t≤e at tlo
  rw [Real.dist_eq] at d
  change |infDist x (C:Set X)-t|<e at d
  exact (not_lt_of_ge far) (by linarith only [(abs_lt.mp d).2,tlo])

theorem lipschitz_nearCollar {e:ℝ} (ep:0<e):
    LipschitzWith e.toNNReal⁻¹ (nearCollar (X:=X) ep):=by
  rw [lipschitzWith_iff_dist_le_mul]
  intro C D
  apply (BoundedContinuousFunction.dist_le (mul_nonneg (by positivity) dist_nonneg)).mpr
  intro x
  have U:dist (infDist x C) (infDist x D)≤dist C D:=by simpa only [NNReal.coe_one,one_mul] using (NonemptyCompacts.lipschitz_infDist_const x).dist_le_mul C D
  exact ((lipschitzWith_thickenedIndicator ep (Iic e)).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left U (by positivity))

variable [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Joint continuity is in the Hausdorff topology of a selected *new* support, and in the ordinary weak topology of the combined *old* critical cluster areas. It does not involve individual nearcritical cluster area measures. -/
theorem continuous_old_area_at_new_support {e:ℝ}(ep:0<e)(φ:X→ᵇℝ≥0):
    Continuous (fun s:NonemptyCompacts X×FiniteMeasure X=>s.2.testAgainstNN (φ*nearCollar ep s.1)):=by
  apply continuous_iff_continuousAt.mpr
  intro q
  exact testAgainst_moving continuous_snd.continuousAt
    ((lipschitz_fixed_mul φ).continuous.continuousAt.comp ((lipschitz_nearCollar ep).continuous.continuousAt.comp continuous_fst.continuousAt))

/-- The selected support may be random and correlated with the critical measure; only their ordinary joint law is needed. -/
theorem soft_old_area_continuous_mapping {Ω:Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {l:Filter I}{laws:I→ProbabilityMeasure Ω}{target:ProbabilityMeasure Ω}(conv:Tendsto laws l (𝓝 target))
    (pick:Ω→NonemptyCompacts X×FiniteMeasure X)(select:Continuous pick){e:ℝ}(ep:0<e)(φ:X→ᵇℝ≥0):
    let f:=fun ω:Ω=>(pick ω).2.testAgainstNN (φ*nearCollar ep (pick ω).1)
    Tendsto (fun i=>(laws i).map f) l (𝓝 (target.map f)):=by
  intro f
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous laws target conv ((continuous_old_area_at_new_support ep φ).comp select)

#print axioms lipschitz_nearCollar
#print axioms continuous_old_area_at_new_support
#print axioms soft_old_area_continuous_mapping
end KiwiLean.R404.UnmarkedArea
end
