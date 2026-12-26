import KiwiLean.R404.Dec26PositivePanelLimit
/-! An arbitrary finite Boolean vote insensitive to discarded inputs
needs all-YES joint prices only for the eligible subfamily. Ineligible
dummy entries never impose a probability assumption. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set MeasureTheory Filter
open scoped Classical Topology
noncomputable section

theorem finite_formula_from_eligible {Ω I:Type*} [MeasurableSpace Ω] [Fintype I]
    (μ:ℕ→Measure Ω)[∀n,IsFiniteMeasure (μ n)] (E:ℕ→I→Set Ω)
    (me:∀n i,MeasurableSet (E n i))(mask:I→Prop)
    (positive:∀A:Finset I,(∀i∈A,mask i)→∃z:ℝ,Tendsto (fun n=>(μ n).real (cylinder (E n) A ∅)) atTop (𝓝 z))
    (vote:(I→Prop)→Prop)(fixed:∀T,vote T↔vote (fun i=>mask i ∧ T i)):
    ∃z:ℝ,Tendsto (fun n=>(μ n).real {ω|vote (fun i=>ω∈E n i)}) atTop (𝓝 z):=by
  classical
  let B:=fun n i=>if mask i then E n i else ∅
  have bm (n) (i):MeasurableSet (B n i):=by
    unfold B
    split
    · exact me _ _
    exact MeasurableSet.empty
  have m (n) (i) (ω):ω∈B n i ↔ mask i ∧ ω∈E n i:=by by_cases h:mask i <;> simp [B,h]
  have pos (A:Finset I):∃z:ℝ,Tendsto (fun n=>(μ n).real (cylinder (B n) A ∅)) atTop (𝓝 z):=by
    by_cases h:∀i∈A,mask i
    · obtain ⟨z,ok⟩:=positive A h
      refine ⟨z,ok.congr (fun n=>congrArg (μ n).real ?_)⟩
      ext ω
      simp [cylinder,m]
      exact ⟨fun a i mi=>⟨h i mi,a i mi⟩,fun a i mi=>(a i mi).2⟩
    push Not at h
    obtain ⟨i,hi,no⟩:=h
    have zero (n):cylinder (B n) A ∅=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun ω a=>no ((m n i ω).mp (a.1 i hi)).1
    refine ⟨0,?_⟩
    simp only [zero,measureReal_empty]
    exact tendsto_const_nhds
  obtain ⟨z,limit⟩:=finite_formula_from_positive μ B bm pos (fun bits=>vote (fun i=>bits i=true))
  refine ⟨z,limit.congr (fun n=>congrArg (μ n).real ?_)⟩
  ext ω
  simp only [mem_ofPred_eq,wireBits,decide_eq_true_eq,m]
  exact (fixed _).symm

#print axioms finite_formula_from_eligible
end
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
