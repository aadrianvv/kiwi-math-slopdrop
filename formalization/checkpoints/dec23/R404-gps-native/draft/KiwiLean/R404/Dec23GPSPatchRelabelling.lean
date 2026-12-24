import KiwiLean.R404.Dec23GPSCanonicalPatchRead
/-! The canonical all-terminal graph predicate descends to an unlabelled
atlas of compact parent/child bags. A different bijection may be used
in each patch, and cycles or repeated uses of a child are allowed. -/
noncomputable section
open Real Set Relation Function Filter Metric TopologicalSpace
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSNetwork.Overlap
variable {J V E I X W F:Type*} [MetricSpace X]

theorem finite_relabel (a:V≃W) (b:E≃F) (u v:E→V) (hit:I→V→Prop):
    finiteRead u v hit →
      finiteRead (fun e=>a (u (b.symm e))) (fun e=>a (v (b.symm e))) (fun i w=>hit i (a.symm w)):=by
  rintro ⟨x,H⟩;refine ⟨a x,fun i=>?_⟩
  obtain ⟨y,yes,walk⟩:=H i
  refine ⟨a y,by simpa only [Equiv.symm_apply_apply] using yes,walk.lift a ?_⟩
  rintro s t ⟨e,rfl,rfl⟩
  exact ⟨b e,by simp,by simp⟩

private theorem canonical_forward (a:V≃W) (b:E≃F) (patch:V→J) (s t:E→J)
    (p:V→NonemptyCompacts X) (c:E→NonemptyCompacts X) (hit:I→V→Prop):
    canonicalPatchRead patch s t p c hit→
      canonicalPatchRead (patch ∘ a.symm) (s ∘ b.symm) (t ∘ b.symm) (p ∘ a.symm) (c ∘ b.symm) (fun i w=>hit i (a.symm w)):=by
  rintro ⟨u,v,H,ans⟩
  refine ⟨fun e=>a (u (b.symm e)),fun e=>a (v (b.symm e)),?_,finite_relabel a b u v hit ans⟩
  intro e;simpa only [Function.comp_apply,Equiv.symm_apply_apply] using H (b.symm e)

theorem canonical_relabel (a:V≃W) (b:E≃F) (patch:V→J) (s t:E→J)
    (p:V→NonemptyCompacts X) (c:E→NonemptyCompacts X) (hit:I→V→Prop):
    canonicalPatchRead patch s t p c hit ↔
      canonicalPatchRead (patch ∘ a.symm) (s ∘ b.symm) (t ∘ b.symm) (p ∘ a.symm) (c ∘ b.symm) (fun i w=>hit i (a.symm w)):=by
  refine ⟨canonical_forward a b patch s t p c hit,fun H=>?_⟩
  have K:=canonical_forward a.symm b.symm _ _ _ _ _ _ H
  simpa only [Function.comp_def,Equiv.symm_symm,Equiv.symm_apply_apply] using K
#print axioms canonical_relabel
end KiwiLean.R404.Triangular.GPSNetwork.Overlap
