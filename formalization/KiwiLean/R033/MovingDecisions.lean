import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
/-! An actual almost-everywhere continuous mapping theorem with moving
accept/reject decisions. Neither the finite original decision rule nor
the limiting decision has to be globally continuous. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter
open scoped ENNReal Topology

theorem weak_moving_decisions {U V:Type*} [MeasurableSpace U] [TopologicalSpace U]
    [OpensMeasurableSpace U] [HasOuterApproxClosed U]
    [MeasurableSpace V] [TopologicalSpace V] [OpensMeasurableSpace V]
    {P:ℕ→ProbabilityMeasure U}{μ:ProbabilityMeasure U}(weak:Tendsto P atTop (𝓝 μ))
    (fn:ℕ→U→V)(g:U→V)(mf:∀n,Measurable (fn n))(mg:Measurable g)
    (smooth:∀ᵐx ∂(μ:Measure U),ContinuousAt g x)
    (tail:Tendsto (fun n=>(P n:Measure U) {x|fn n x≠g x}) atTop (𝓝 0)):
    Tendsto (fun n=>(P n).map (fn n)) atTop (𝓝 (μ.map g)):=by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro C hc
  let D:=g ⁻¹' C
  let a:=fun n=>(P n:Measure U) (closure D)
  let b:=fun n=>(P n:Measure U) {x|fn n x≠g x}
  have bound(n):((P n).map (fn n):Measure V) C≤a n+b n:=by
    rw [ProbabilityMeasure.map_apply' _ (mf n).aemeasurable hc.measurableSet]
    apply (measure_mono (t:=closure D ∪ {x|fn n x≠g x}) ?_).trans (measure_union_le _ _)
    intro x h
    by_cases q:fn n x=g x
    · exact Or.inl (subset_closure (q ▸ h : g x∈C))
    · exact Or.inr q
  have aecl:(μ:Measure U) (closure D)≤(μ:Measure U) D:=by
    apply measure_mono_ae
    filter_upwards [smooth] with x c h
    have hc':g x∈closure (g '' D):=mem_closure_image c h
    have sub:g '' D⊆C:=image_preimage_subset g C
    change g x∈C
    simpa only [hc.closure_eq] using (closure_mono sub hc')
  calc
    _ ≤ atTop.limsup (a+b):=limsup_le_limsup (Eventually.of_forall bound)
    _ = _ := ENNReal.limsup_add_of_right_tendsto_zero (show Tendsto b atTop (𝓝 0) from tail) a
    _ ≤ (μ:Measure U) (closure D):=ProbabilityMeasure.limsup_measure_closed_le_of_tendsto weak isClosed_closure
    _ ≤ (μ:Measure U) D:=aecl
    _ = _ := (ProbabilityMeasure.map_apply' μ mg.aemeasurable hc.measurableSet).symm

theorem splice_continuous_off_boundary {U V:Type*}[TopologicalSpace U][TopologicalSpace V]
    (new old:U→V)(hnew:Continuous new)(hold:Continuous old)(A:Set U)
    [DecidablePred (·∈A)] {x:U}(off:x∉frontier A):
    ContinuousAt (fun z=>if z∈A then new z else old z) x:=by
  rw [←Set.mem_compl_iff,compl_frontier_eq_union_interior] at off
  obtain inside|outside:=off
  · apply hnew.continuousAt.congr
    filter_upwards [mem_interior_iff_mem_nhds.mp inside] with z hz
    simp [hz]
  · apply hold.continuousAt.congr
    filter_upwards [mem_interior_iff_mem_nhds.mp outside] with z hz
    simp [show z∉A from hz]

#print axioms weak_moving_decisions
#print axioms splice_continuous_off_boundary
end KiwiLean.R033
