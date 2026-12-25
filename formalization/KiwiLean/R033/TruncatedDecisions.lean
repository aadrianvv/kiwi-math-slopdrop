import KiwiLean.R033.MovingDecisions
import Mathlib.Topology.Algebra.Order.LiminfLimsup
/-! An iterated truncation mapping theorem. A compact-window proxy may be
almost everywhere continuous even though the full infinite-horizon
survival decision is discontinuous everywhere on its support. The
two tail estimates have different laws and are not interchanged. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter
open scoped ENNReal Topology

theorem decision_push_close {U V:Type*} [MeasurableSpace U] [MeasurableSpace V]
    (μ:ProbabilityMeasure U) (f g:U→V)(mf:Measurable f)(mg:Measurable g)
    {C:Set V}(mc:MeasurableSet C):
    (μ.map f:Measure V) C≤(μ.map g:Measure V) C+(μ:Measure U) {x| f x≠g x}:=by
  simp only [ProbabilityMeasure.map_apply' _ mf.aemeasurable mc,
    ProbabilityMeasure.map_apply' _ mg.aemeasurable mc]
  apply (measure_mono (t:=g ⁻¹' C ∪ {x| f x≠g x}) ?_).trans (measure_union_le _ _)
  intro x hx
  by_cases e:f x=g x
  · exact Or.inl (show g x∈C from e ▸ hx) 
  · exact Or.inr e

theorem weak_decisions_by_truncation {U V:Type*} [MeasurableSpace U] [TopologicalSpace U]
    [OpensMeasurableSpace U] [HasOuterApproxClosed U]
    [MeasurableSpace V] [TopologicalSpace V] [OpensMeasurableSpace V] [HasOuterApproxClosed V]
    {P:ℕ→ProbabilityMeasure U}{μ:ProbabilityMeasure U}(weak:Tendsto P atTop (𝓝 μ))
    (fn:ℕ→U→V)(g:U→V)(proxy:ℕ→U→V)
    (mf:∀n,Measurable (fn n))(mg:Measurable g)(mp:∀j,Measurable (proxy j))
    (smooth:∀j,∀ᵐx ∂(μ:Measure U),ContinuousAt (proxy j) x)
    (e d:ℕ→ℝ≥0∞)(ez:Tendsto e atTop (𝓝 0))(dz:Tendsto d atTop (𝓝 0))
    (finiteTail:∀j,∀ᶠ n in atTop,(P n:Measure U) {x|fn n x≠proxy j x}≤e j)
    (limitTail:∀j,(μ:Measure U) {x|proxy j x≠g x}≤d j):
    Tendsto (fun n=>(P n).map (fn n)) atTop (𝓝 (μ.map g)):=by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro C hc
  let L:=atTop.limsup (fun n=>((P n).map (fn n):Measure V) C)
  let t:=(μ.map g:Measure V) C
  have H(j:ℕ):L≤(t+d j)+e j:=by
    let B:=fun n=>((P n).map (proxy j):Measure V) C
    have comp:∀ᶠ n in atTop,((P n).map (fn n):Measure V) C≤B n+e j:=by
      filter_upwards [finiteTail j] with n hn
      exact (decision_push_close (P n) _ _ (mf n) (mp j) hc.measurableSet).trans (add_le_add le_rfl hn)
    have prox:Tendsto (fun n=>(P n).map (proxy j)) atTop (𝓝 (μ.map (proxy j))):=by
      apply weak_moving_decisions weak (fun _=>proxy j) (proxy j) (fun _=>mp j) (mp j) (smooth j)
      simp
    calc L ≤ atTop.limsup (fun n=>B n+e j) :=limsup_le_limsup comp
         _ = atTop.limsup B + e j:=limsup_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)
         _ ≤ (μ.map (proxy j):Measure V) C+e j:=add_le_add (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto prox hc) le_rfl
         _ ≤ _ :=add_le_add ((decision_push_close μ _ _ (mp j) mg hc.measurableSet).trans (add_le_add le_rfl (limitTail j))) le_rfl
  have lt':Tendsto (fun j=>(t+d j)+e j) atTop (𝓝 t):=by
    simpa only [add_zero] using ((tendsto_const_nhds (x:=t)).add dz).add ez
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds lt' H

#print axioms weak_decisions_by_truncation
end KiwiLean.R033
