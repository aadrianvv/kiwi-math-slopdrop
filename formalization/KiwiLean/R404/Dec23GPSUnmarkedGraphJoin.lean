import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Sequences

/-! Separate published unmarked convergence statements suffice. Suppose B
is a critical observable (possibly carrying the entire loop or cluster
family), X its continuous critical quad-state projection and Z a finite
pivotal measure, measurable in X in the limit. The converging laws of B
and (X,Z) force the law of (B,Z), even if B is not measurable in X. No
new joint ensemble prior and no independence of critical observables. -/
noncomputable section
open Real Set Function Filter MeasureTheory
open scoped ENNReal Topology Classical
namespace KiwiLean.R404.GPSUnmarked
variable {A B X:Type*} [MetricSpace A] [MetricSpace B] [MetricSpace X]
  [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
  [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

omit [MetricSpace A] [MetricSpace X] [BorelSpace A] [SecondCountableTopology A] [BorelSpace X] [SecondCountableTopology X] in
theorem only_graph_join (Q:ProbabilityMeasure (A×B)) (m:ProbabilityMeasure A)
    (read:A→X) (mr:Measurable read) (f:X→B) (mf:Measurable f)
    (first:Q.map Prod.fst=m)
    (obs:Q.map (fun p=>(read p.1,p.2))=m.map (fun a=>(read a,f (read a)))):
    Q=m.map (fun a=>(a,f (read a))):=by
  let D:X×B→Prop:=fun p=>p.2=f p.1
  have md:MeasurableSet {p|D p}:=measurableSet_eq_fun measurable_snd (mf.comp measurable_fst)
  have old:∀ᵐ p ∂(m.map (fun a=>(read a,f (read a))):Measure (X×B)),D p:=
    (ae_map_iff (mr.prodMk (mf.comp mr)).aemeasurable md).mpr (Eventually.of_forall (fun _=>rfl))
  rw [←obs] at old
  have yes:∀ᵐ p ∂(Q:Measure (A×B)),p.2=f (read p.1):=
    ae_of_ae_map ((mr.comp measurable_fst).prodMk measurable_snd).aemeasurable old
  let stitch:=fun a:A=>(a,f (read a))
  have sm:Measurable stitch:=measurable_id.prodMk (mf.comp mr)
  have eq:(@id (A×B))=ᵐ[(Q:Measure (A×B))] stitch ∘ Prod.fst:=yes.mono (fun _ H=>Prod.ext rfl H)
  apply Subtype.ext
  change (Q:Measure (A×B))=(m:Measure A).map stitch
  rw [←first,ProbabilityMeasure.toMeasure_map,Measure.map_map sm measurable_fst,←Measure.map_congr eq,Measure.map_id]

private theorem tight_seq {Y:Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [CompleteSpace Y] {p:ℕ→ProbabilityMeasure Y} {m:ProbabilityMeasure Y}
    (conv:Tendsto p atTop (𝓝 m)):IsTightMeasureSet {μ:Measure Y|∃n,(p n:Measure Y)=μ}:=by
  have S:IsCompact (closure (Set.range p)):=conv.isCompact_insert_range.of_isClosed_subset isClosed_closure
    (closure_minimal (subset_insert _ _) conv.isCompact_insert_range.isClosed)
  have T:=isTightMeasureSet_of_isCompact_closure S
  convert T using 1
  ext μ;constructor
  · rintro ⟨n,rfl⟩;exact ⟨p n,⟨n,rfl⟩,rfl⟩
  · rintro ⟨_,⟨n,rfl⟩,rfl⟩;exact ⟨n,rfl⟩

omit [SecondCountableTopology X] in
theorem unmarked_graph_join [CompleteSpace A] [CompleteSpace B]
    {I:Type*} {l:Filter I} [l.IsCountablyGenerated]
    (Q:I→ProbabilityMeasure (A×B)) (m:ProbabilityMeasure A) (read:A→X) (cr:Continuous read)
    (f:X→B) (mf:Measurable f)
    (first:Tendsto (fun n=>(Q n).map Prod.fst) l (𝓝 m))
    (obs:Tendsto (fun n=>(Q n).map (fun p=>(read p.1,p.2))) l (𝓝 (m.map (fun a=>(read a,f (read a)))))):
    Tendsto Q l (𝓝 (m.map (fun a=>(a,f (read a))))):=by
  let peek:=fun p:A×B=>(read p.1,p.2)
  have cp:Continuous peek:=(cr.comp continuous_fst).prodMk continuous_snd
  let target:=m.map (fun a=>(read a,f (read a)))
  apply Filter.tendsto_of_subseq_tendsto
  intro ns sub
  let v:=fun n=>Q (ns n)
  have h1:Tendsto (fun n=>(v n).map Prod.fst) atTop (𝓝 m):=first.comp sub
  have hp:Tendsto (fun n=>(v n).map peek) atTop (𝓝 target):=obs.comp sub
  have h2:Tendsto (fun n=>(v n).map Prod.snd) atTop (𝓝 (target.map Prod.snd)):=by
    apply (((ProbabilityMeasure.continuous_map (continuous_snd:Continuous (@Prod.snd X B))).tendsto target).comp hp).congr
    intro n;apply Subtype.ext
    change ((v n:Measure (A×B)).map peek).map Prod.snd=(v n:Measure (A×B)).map Prod.snd
    rw [Measure.map_map measurable_snd cp.measurable];rfl
  let P: Set (Measure (A×B)):={μ|∃n,(v n:Measure (A×B))=μ}
  have T:IsTightMeasureSet P:=by
    apply IsTightMeasureSet.prodMk
    · apply (tight_seq h1).subset
      rintro μ ⟨ρ,⟨n,en⟩,pr⟩
      exact ⟨n,(congrArg Measure.fst en).trans pr⟩
    · apply (tight_seq h2).subset
      rintro μ ⟨ρ,⟨n,en⟩,pr⟩
      exact ⟨n,(congrArg Measure.snd en).trans pr⟩
  have C:IsCompact (closure (Set.range v)):=by
    apply isCompact_closure_of_isTightMeasureSet (T.subset ?_)
    rintro μ ⟨ρ,⟨n,en⟩,pr⟩
    exact ⟨n,(congrArg (fun t:ProbabilityMeasure (A×B)=>(t:Measure (A×B))) en).trans pr⟩
  obtain ⟨q,_,ms,inc,subconv⟩:=C.tendsto_subseq (fun n=>subset_closure (mem_range_self (f:=v) n))
  have fst:q.map Prod.fst=m:=tendsto_nhds_unique
    (((ProbabilityMeasure.continuous_map (continuous_fst:Continuous (@Prod.fst A B))).tendsto q).comp subconv)
    (h1.comp inc.tendsto_atTop)
  have joint:q.map peek=target:=tendsto_nhds_unique (((ProbabilityMeasure.continuous_map cp).tendsto q).comp subconv) (hp.comp inc.tendsto_atTop)
  refine ⟨ms,?_⟩
  exact (only_graph_join q m read cr.measurable f mf fst joint) ▸ subconv

#print axioms only_graph_join
#print axioms unmarked_graph_join
end KiwiLean.R404.GPSUnmarked
