import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-! Compact two-point relations are read by minimum costs. Both halves
of the continuity proof use Vietoris opens; no label, atom or
non-tangency of any component is required. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryRelation
open Set TopologicalSpace Topology
variable {X:Type*} [TopologicalSpace X]

def cheapest (f:X→ℝ) (cf:Continuous f) (C:NonemptyCompacts X) : ℝ :=
  f (C.isCompact.exists_isMinOn C.nonempty cf.continuousOn).choose

theorem cheapest_attained (f:X→ℝ)(cf:Continuous f)(C:NonemptyCompacts X) :
    ∃x∈(C:Set X), f x=cheapest f cf C ∧ ∀y∈(C:Set X), f x≤f y := by
  let e:=C.isCompact.exists_isMinOn C.nonempty cf.continuousOn
  exact ⟨e.choose,e.choose_spec.1,rfl,fun _ hy=>e.choose_spec.2 hy⟩

theorem cheapest_lt (f:X→ℝ)(cf:Continuous f)(C:NonemptyCompacts X)(a:ℝ):
    cheapest f cf C<a ↔ ∃x∈(C:Set X), f x<a := by
  obtain ⟨x,hx,eq,le⟩:=cheapest_attained f cf C
  rw [←eq];exact ⟨fun h=>⟨x,hx,h⟩,fun ⟨_,hx,h⟩=>(le _ hx).trans_lt h⟩

theorem continuous_cheapest (f:X→ℝ)(cf:Continuous f):Continuous (cheapest f cf) := by
  apply continuous_iff_continuousAt.mpr
  intro C
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have hlc:(C:Set X)⊆{x|l<f x} := by
      obtain ⟨x,_,eq,le⟩:=cheapest_attained f cf C
      exact fun y hy=>hl.trans_le (eq ▸ le y hy)
    filter_upwards [(NonemptyCompacts.isOpen_subsets_of_isOpen
      (isOpen_lt continuous_const cf)).mem_nhds hlc] with D hd
    obtain ⟨x,hx,eq,_⟩:=cheapest_attained f cf D
    exact eq ▸ hd hx
  · intro u hu
    obtain ⟨x,hx,lt⟩:=(cheapest_lt f cf C u).mp hu
    have non:((C:Set X)∩{x|f x<u}).Nonempty:=⟨x,hx,lt⟩
    filter_upwards [(NonemptyCompacts.isOpen_inter_nonempty_of_isOpen
      (isOpen_lt cf continuous_const)).mem_nhds non] with D hd
    obtain ⟨z,hz,sz⟩:=hd
    exact (cheapest_lt f cf D u).mpr ⟨z,hz,sz⟩

#print axioms continuous_cheapest
end KiwiLean.R404.OrdinaryRelation
end
