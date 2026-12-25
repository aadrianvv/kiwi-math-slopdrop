import KiwiLean.R404.Dec24CompactGraphLaw
/-! # One ordinary weak marginal suffices to transport a single synchronized finite record
No time, pair law, or independent copy is part of the hypothesis. -/
noncomputable section
namespace KiwiLean.R404.PhysicalGraphLaw
open Set Filter MeasureTheory Topology
open scoped ENNReal Topology
variable {A B W I:Type*} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [CompactSpace A]
    [MetricSpace B] [MeasurableSpace B] [BorelSpace B] [CompactSpace B] [MeasurableSpace W]
theorem one_record_projection (K:Set (A×B))
    (unique:Function.Injective (fun z:closure K=>z.val.1))
    (ext:I→W→A) (nat:I→W→B) (me:∀i,Measurable (ext i)) (mn:∀i,Measurable (nat i))
    (physical:∀i w,(ext i w,nat i w)∈K) {l:Filter I} [NeBot l]
    (p:I→ProbabilityMeasure W) (u:ProbabilityMeasure A)
    (weak:Tendsto (fun i=>(p i).map (ext i)) l (𝓝 u)):
    ∃v:ProbabilityMeasure B,Tendsto (fun i=>(p i).map (nat i)) l (𝓝 v):=by
  let F:=closure K
  let : CompactSpace F:=isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let obs (i:I)(w:W):F:=⟨(ext i w,nat i w),subset_closure (physical i w)⟩
  have mob(i:I):Measurable (obs i):=((me i).prodMk (mn i)).subtype_mk
  let f (z:F):=z.val.1
  let g (z:F):=z.val.2
  have cf:Continuous f:=continuous_fst.comp continuous_subtype_val
  have cg:Continuous g:=continuous_snd.comp continuous_subtype_val
  let b:=fun i=>(p i).map (obs i)
  have first(i:I):(b i).map f=(p i).map (ext i):=by
    apply Subtype.ext
    change ((p i:Measure W).map _).map f=(p i:Measure W).map _
    rw [Measure.map_map cf.measurable (mob i)];rfl
  have second(i:I):(b i).map g=(p i).map (nat i):=by
    apply Subtype.ext
    change ((p i:Measure W).map _).map g=(p i:Measure W).map _
    rw [Measure.map_map cg.measurable (mob i)];rfl
  obtain ⟨z,_,L⟩:=lift_compact_sensing f cf unique b u (weak.congr (fun i=>(first i).symm))
  exact ⟨z.map g,(ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous b z L cg).congr second⟩
#print axioms one_record_projection
end KiwiLean.R404.PhysicalGraphLaw
