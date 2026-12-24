import Mathlib.Data.Fintype.Sum
import KiwiLean.R418.SetIndiscernible
import Mathlib.Data.Finset.Union

/-! Finite internal names preserve free exchange of all remaining entries in an
indiscernible set, over the *same* external named base. -/
namespace KiwiLean.R418.CanonicalLayers
open Finset
variable {α:Type*}

theorem set_indisc_outside_internal_names [DecidableEq α] (G:Subgroup (Equiv.Perm α)) (A:Set α) (D P:Finset α)
    (ind:SetIndiscernible G A D) (inside:∀x∈P,x∈A):
    SetIndiscernible G (A\(P:Set α)) (D∪P) := by
  classical
  intro n p q
  let W:Set α:=A\(P:Set α)
  let extend (a:Fin n↪W) : P⊕Fin n→A:=
    Sum.elim (fun t:P=>⟨t.val,inside _ t.property⟩) (fun i=>⟨(a i).val,(a i).property.1⟩)
  have inject (a:Fin n↪W):Function.Injective (extend a):=by
    rintro (t|i) (v|j) e
    · exact congrArg (Sum.inl (β:=Fin n)) (Subtype.ext (congrArg (fun x:A=>x.val) e))
    · exact ((a j).property.2 (show (a j).val∈P from (congrArg (fun x:A=>x.val) e) ▸ t.property)).elim
    · exact ((a i).property.2 (show (a i).val∈P from (congrArg (fun x:A=>x.val) e).symm ▸ v.property)).elim
    · exact congrArg (Sum.inr (α:=P)) (a.injective (Subtype.ext (congrArg (fun x:A=>x.val) e)))
  obtain ⟨g,hg,fg,move⟩:=set_indisc_index ind ⟨extend p,inject p⟩ ⟨extend q,inject q⟩
  exact ⟨g,hg,fun x hx=>(mem_union.mp hx).elim (fg x) (fun h=>move (.inl ⟨x,h⟩)),fun i=>move (.inr i)⟩

#print axioms set_indisc_outside_internal_names
end KiwiLean.R418.CanonicalLayers
