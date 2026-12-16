import KiwiLean.R412.ThreePieces

/-!
# R412: the short forest in the physically tripled diagram

The old short forest embeds as the left summands. The new
degree-two cut vertices are isolated there. Replacing the
other edges by the three-link routes preserves connectivity
of the full graph without any simplicity assumption on its
original incidence relation.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Diagram

variable {V E : Type*} {S : Finset E}

namespace Incisions

variable (H : Diagram V E)

def intact (S : Finset E) : Finset (Cells S) := (univ : Finset ↥S).image Sum.inl

theorem mem_intact (e : ↥S) : (.inl e : Cells S) ∈ intact S :=
  mem_image_of_mem _ (mem_univ _)

theorem intact_iff (x y : V) :
    (split H S).Linked (intact S) (.inl x) (.inl y) ↔ H.Linked S x y := by
  constructor
  · intro h P hp
    apply h (Sum.elim P (fun _ => False))
    intro i hi
    obtain ⟨e,_,rfl⟩ := mem_image.mp hi
    exact hp e.val e.property
  intro h P hp
  exact h (fun u => P (.inl u)) fun e he => hp _ (mem_intact ⟨e,he⟩)

theorem across (x : V) (b : Long S × Bool) :
    ¬(split H S).Linked (intact S) (.inl x) (.inr b) := by
  intro h
  have hh := h (Sum.elim (fun _ => True) (fun _ => False)) (by
    intro i hi
    obtain ⟨e,_,rfl⟩ := mem_image.mp hi
    rfl)
  exact hh.mp trivial

theorem private_iff (a b : Long S × Bool) :
    (split H S).Linked (intact S) (.inr a) (.inr b) ↔ a = b := by
  constructor
  · intro h
    have hh := h (Sum.elim (fun _ => False) (fun y => a = y)) (by
      intro i hi
      obtain ⟨e,_,rfl⟩ := mem_image.mp hi
      rfl)
    exact hh.mp rfl
  rintro rfl
  exact Linked.refl _

theorem intact_mem {j : Cells S} (hj : j ∈ intact S) :
    ∃ f : ↥S, Sum.inl f = j := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp hj
  exact ⟨f,rfl⟩

theorem forest (hf : H.Forest S) : (split H S).Forest (intact S) := by
  intro i hi hh
  obtain ⟨e,_,rfl⟩ := mem_image.mp hi
  apply hf e.val e.property
  intro P hp
  let _ : DecidableEq (Cells S) := Classical.typeDecidableEq _
  apply hh (Sum.elim P (fun _ => False))
  intro j hj
  obtain ⟨hn,hj⟩ := mem_erase.mp hj
  obtain ⟨f,rfl⟩ := intact_mem hj
  exact hp f.val (mem_erase.mpr ⟨fun h => hn (congrArg Sum.inl (Subtype.ext h)),f.property⟩)

theorem connected [Fintype E] (hc : H.Whole) (S : Finset E) : (split H S).Whole := by
  have hc' (x y : V) : (split H S).Linked univ (.inl x) (.inl y) := by
    intro P hp
    refine hc x y (fun z => P (.inl z)) ?_
    intro e _
    by_cases he : e ∈ S
    · exact hp (.inl ⟨e,he⟩) (mem_univ _)
    let l : Long S := ⟨e,he⟩
    have h₀ : P (.inl (H.src e)) ↔ P (.inr (l,false)) := hp (.inr (l,0)) (mem_univ _)
    have h₁ : P (.inr (l,false)) ↔ P (.inr (l,true)) := hp (.inr (l,1)) (mem_univ _)
    have h₂ : P (.inr (l,true)) ↔ P (.inl (H.dst e)) := hp (.inr (l,2)) (mem_univ _)
    exact h₀.trans (h₁.trans h₂)
  have old (a : Tripling.Cluster V (Long S)) : ∃ x, (split H S).Linked univ a (.inl x) := by
    rcases a with x|⟨l,b⟩
    · exact ⟨_,.refl _⟩
    cases b
    · exact ⟨H.src l.val,(Linked.edge (H := split H S) (e := .inr (l,0)) (mem_univ _)).symm⟩
    exact ⟨H.dst l.val,Linked.edge (H := split H S) (e := .inr (l,2)) (mem_univ _)⟩
  intro a b
  obtain ⟨x,hx⟩ := old a
  obtain ⟨y,hy⟩ := old b
  exact hx.trans ((hc' x y).trans hy.symm)

end Incisions
end KiwiLean.R412.Routing.Diagram
