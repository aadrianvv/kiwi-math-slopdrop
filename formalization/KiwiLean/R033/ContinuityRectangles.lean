import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Continuity rectangles determine weak convergence to a product law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set TopologicalSpace ProbabilityTheory MeasureTheory Filter
open scoped ENNReal NNReal Topology MeasureTheory

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [OpensMeasurableSpace X] [OpensMeasurableSpace Y]

def continuityTests (μ : Measure X) : Set (Set X) :=
  {A | MeasurableSet A ∧ μ (frontier A) = 0}

omit [OpensMeasurableSpace X] in
theorem continuityTests_pi (μ : Measure X) : IsPiSystem (continuityTests μ) := by
  intro A ha B hb _
  refine ⟨ha.1.inter hb.1, measure_mono_null (frontier_inter_subset A B) ?_⟩
  exact measure_union_null (measure_mono_null inter_subset_left ha.2)
    (measure_mono_null inter_subset_right hb.2)

theorem continuityTests_basis [MetrizableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {A : Set X} (ha : IsOpen A) {x : X} (hx : x ∈ A) :
    ∃ B ∈ continuityTests μ, B ∈ 𝓝 x ∧ B ⊆ A := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨r,rp,sub⟩ := Metric.isOpen_iff.mp ha x hx
  obtain ⟨s,⟨sp,sr⟩,zero⟩ := exists_null_frontier_thickening μ {x} rp
  rw [Metric.thickening_singleton] at zero
  exact ⟨Metric.ball x s,⟨Metric.isOpen_ball.measurableSet,zero⟩,Metric.ball_mem_nhds _ sp,
    (Metric.ball_subset_ball sr.le).trans sub⟩

theorem tendsto_product_by_rectangles [MetrizableSpace X] [MetrizableSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    {P : ℕ → ProbabilityMeasure (X × Y)} {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (rect : ∀ A ∈ continuityTests (μ : Measure X), ∀ B ∈ continuityTests (ν : Measure Y),
      Tendsto (fun n => (P n : Measure (X × Y)).real (A ×ˢ B)) atTop
        (𝓝 ((μ : Measure X).real A * (ν : Measure Y).real B))) :
    Tendsto P atTop (𝓝 (μ.prod ν)) := by
  apply ((continuityTests_pi (μ : Measure X)).prod
    (continuityTests_pi (ν : Measure Y))).tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨A,ha,B,hb,rfl⟩
    exact ha.1.prod hb.1
  · rintro U hu ⟨x,y⟩ hxy
    obtain ⟨V,W,hv,hw,hx,hy,sub⟩ := isOpen_prod_iff.mp hu x y hxy
    obtain ⟨A,ma,na,av⟩ := continuityTests_basis (μ : Measure X) hv hx
    obtain ⟨B,mb,nb,bw⟩ := continuityTests_basis (ν : Measure Y) hw hy
    exact ⟨_,⟨A,ma,B,mb,rfl⟩,prod_mem_nhds na nb,(prod_mono av bw).trans sub⟩
  · rintro _ ⟨A,ha,B,hb,rfl⟩
    apply NNReal.tendsto_coe.mp
    have H := rect A ha B hb
    simp only [Measure.real,← ENNReal.toReal_mul,← Measure.prod_prod] at H
    exact H

#print axioms tendsto_product_by_rectangles
end KiwiLean.R033
