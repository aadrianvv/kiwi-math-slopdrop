import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Tactic

/-! The off-diagonal part of the one-box Young branching relation DU=I+UD:
for two distinct same-degree diagrams, a common cover and a common covered
diagram are in explicit bijection (meet/join); both fibers have at most one element. -/
namespace KiwiLean.S0047.CriticalHook.YoungGraph
noncomputable section
open scoped Classical

def Above (p q:YoungDiagram) := {w:YoungDiagram // p≤w ∧ q≤w ∧ w.card=p.card+1}
def Below (p q:YoungDiagram) := {w:YoungDiagram // w≤p ∧ w≤q ∧ w.card+1=p.card}

lemma size_mono {p q:YoungDiagram} (h:p≤q) : p.card≤q.card := Finset.card_le_card h

lemma eq_of_nested_area {p q:YoungDiagram} (h:p≤q) (le:q.card≤p.card) : p=q := by
  have E:p.cells=q.cells:=Finset.eq_of_subset_of_card_le h le
  exact SetLike.ext fun i=>by change i∈p.cells ↔ i∈q.cells;rw [E]

lemma valuation (p q:YoungDiagram) : (p⊔q).card+(p⊓q).card=p.card+q.card := by
  unfold YoungDiagram.card
  rw [YoungDiagram.cells_sup,YoungDiagram.cells_inf]
  exact Finset.card_union_add_card_inter _ _

lemma strict_join {p q:YoungDiagram} (same:p.card=q.card) (diff:p≠q) : p.card<(p⊔q).card := by
  by_contra! h
  have e:=eq_of_nested_area (le_sup_left (a:=p) (b:=q)) h
  have f:=eq_of_nested_area (le_sup_right (a:=p) (b:=q)) (h.trans same.le)
  exact diff (e.trans f.symm)

lemma strict_meet {p q:YoungDiagram} (same:p.card=q.card) (diff:p≠q) : (p⊓q).card<p.card := by
  have v:=valuation p q
  have s:=strict_join same diff
  omega

lemma above_eq {p q:YoungDiagram} (same:p.card=q.card) (diff:p≠q) (a:Above p q) : p⊔q=a.val := by
  have d:=strict_join same diff
  apply eq_of_nested_area (sup_le a.property.1 a.property.2.1)
  have := a.property.2.2
  omega

lemma below_eq {p q:YoungDiagram} (same:p.card=q.card) (diff:p≠q) (b:Below p q) : b.val=p⊓q := by
  have d:=strict_meet same diff
  apply eq_of_nested_area (le_inf b.property.1 b.property.2.1)
  have:=b.property.2.2
  omega

def offDiagonalDiamond {p q:YoungDiagram} (same:p.card=q.card) (diff:p≠q) : Above p q ≃ Below p q where
  toFun a := ⟨p⊓q,inf_le_left,inf_le_right,by
    have e:=above_eq same diff a
    have v:=valuation p q
    have d:=a.property.2.2
    rw [e] at v;omega⟩
  invFun b := ⟨p⊔q,le_sup_left,le_sup_right,by
    have e:=below_eq same diff b
    have v:=valuation p q
    have d:=b.property.2.2
    rw [←e] at v;omega⟩
  left_inv a := Subtype.ext (above_eq same diff a)
  right_inv b := Subtype.ext (below_eq same diff b).symm

#print axioms offDiagonalDiamond
end
end KiwiLean.S0047.CriticalHook.YoungGraph
