import KiwiLean.R404.Dec23GPSPatchLabelKernel

/-! The limiting finite graph decoder is a canonical Borel predicate, not
a random choice of a particular parent selector. It is defined even on
ties or where some geometric parent vanishes. On the full-measure good
set it is the read of ANY compatible tuple of owners. -/
noncomputable section
open Real Set Relation Function Filter Metric TopologicalSpace MeasureTheory
open scoped Classical Topology
namespace KiwiLean.R404.Triangular.GPSNetwork.Overlap
variable {J V E I X:Type*} [MetricSpace X]

def owners (patch:V→J) (s t:E→J) (p:V→NonemptyCompacts X) (c:E→NonemptyCompacts X) (u v:E→V):Prop:=
  ∀e,patch (u e)=s e ∧ patch (v e)=t e ∧ c e≤p (u e) ∧ c e≤p (v e)

def canonicalPatchRead (patch:V→J) (s t:E→J) (p:V→NonemptyCompacts X) (c:E→NonemptyCompacts X)
    (hit:I→V→Prop):Prop:=∃u v:E→V,owners patch s t p c u v ∧ finiteRead u v hit

theorem canonical_patch_iff (patch:V→J) (s t:E→J) (p:V→NonemptyCompacts X) (c:E→NonemptyCompacts X)
    (u v:E→V) (own:owners patch s t p c u v)
    (unique:∀e j k,patch j=patch k→c e≤p j→c e≤p k→j=k) (hit:I→V→Prop):
    canonicalPatchRead patch s t p c hit ↔ finiteRead u v hit:=by
  constructor
  · rintro ⟨a,b,H,ans⟩
    have A:a=u:=funext (fun e=>unique e _ _ ((H e).1.trans (own e).1.symm) (H e).2.2.1 (own e).2.2.1)
    have B:b=v:=funext (fun e=>unique e _ _ ((H e).2.1.trans (own e).2.1.symm) (H e).2.2.2 (own e).2.2.2)
    rwa [A,B] at ans
  · exact fun h=>⟨u,v,own,h⟩

private theorem mex {A B:Type*} [MeasurableSpace A] [Countable B]
    (P:B→A→Prop) (m:∀b,MeasurableSet {a|P b a}):MeasurableSet {a|∃b,P b a}:=by
  have H:{a|∃b,P b a}=⋃b,{a|P b a}:=Set.ext (fun _=>Set.mem_iUnion.symm)
  rw [H];exact MeasurableSet.iUnion m
private theorem mall {A B:Type*} [MeasurableSpace A] [Countable B]
    (P:B→A→Prop) (m:∀b,MeasurableSet {a|P b a}):MeasurableSet {a|∀b,P b a}:=by
  have H:{a|∀b,P b a}=⋂b,{a|P b a}:=Set.ext (fun _=>Set.mem_iInter.symm)
  rw [H];exact MeasurableSet.iInter m

theorem measurable_canonical_patch {Y:Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Finite E] [Finite V] [Finite I]
    (patch:V→J) (s t:E→J) (p:Y→V→NonemptyCompacts X) (c:Y→E→NonemptyCompacts X)
    (cp:∀v,Continuous (fun y=>p y v)) (cc:∀e,Continuous (fun y=>c y e))
    (hit:Y→I→V→Prop) (mh:∀i v,MeasurableSet {y|hit y i v}):
    MeasurableSet {y|canonicalPatchRead patch s t (p y) (c y) (hit y)}:=by
  apply mex;intro a;apply mex;intro b
  apply MeasurableSet.inter
  · apply mall;intro e
    have inc(v:V):MeasurableSet {y|c y e≤p y v}:=(GPSOwner.closed_contains.preimage ((cc e).prodMk (cp v))).measurableSet
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((inc _).inter (inc _)))
  · apply mex;intro v;apply mall;intro i;apply mex;intro w
    exact (mh i w).inter (MeasurableSet.const _)

#print axioms canonical_patch_iff
#print axioms measurable_canonical_patch
end KiwiLean.R404.Triangular.GPSNetwork.Overlap
