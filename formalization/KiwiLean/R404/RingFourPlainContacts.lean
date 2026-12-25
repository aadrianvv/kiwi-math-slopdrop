import KiwiLean.R404.RingWiredExterior
/-! # Four positive contacts in the whole original board for a two-color wire
The terminal is the one central patch, not a forbidden region. An ordinary
path from a bank can be stopped upon its FIRST contact with the patch's
shoulder; this leaves exactly the interaction in the punctured exterior.
Hence the two opposite wired connections are read by four ordinary one-color
visits to the shoulder. Both colors stay on the original common sample. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead
open Set
theorem shoulder_avoids {C W P : Set Site} (off : Disjoint C P) :
    across W P (shore C) ↔ across (W∩Cᶜ) P (shore C) := by
  constructor
  · rintro ⟨x,px,y,hy,path⟩
    have far : x∉C := fun z => disjoint_left.mp off z px
    rcases path.stay_or_first_exit (D:=Cᶜ) far with stay|⟨u,v,p,edge,_,inside⟩
    · exact ⟨x,px,y,hy,stay⟩
    exact ⟨x,px,u,⟨v,by simpa only [mem_compl_iff,not_not] using inside,edge⟩,p⟩
  rintro ⟨x,px,y,hy,p⟩
  exact ⟨x,px,y,hy,p.mono inter_subset_left⟩
theorem four_plain_contacts {C U W P Q A B : Set Site}
    (con:∀x∈C,∀y∈C,Walk C x y)
    (off : Disjoint C (P∪Q)) (off' : Disjoint C (A∪B))
    (crossW : across (W∩Cᶜ) P Q → ¬across (U∪C) A B)
    (crossU : across (W∪C) P Q → ¬across (U∩Cᶜ) A B) :
    (across (W∪C) P Q ∧ across (U∪C) A B) ↔
      (across W P (shore C) ∧ across W Q (shore C)) ∧
      (across U A (shore C) ∧ across U B (shore C)) := by
  have eq (S:Set Site) : (S∩Cᶜ)∪C=S∪C := by ext x; change (_ ∧ ¬ _) ∨ _ ↔ _ ∨ _; tauto
  have w := wired_crossing (W:=W∩Cᶜ) con off
  have u := wired_crossing (W:=U∩Cᶜ) con off'
  rw [eq] at w u
  rw [←shoulder_avoids (off.mono_right subset_union_left),
    ←shoulder_avoids (off.mono_right subset_union_right)] at w
  rw [←shoulder_avoids (off'.mono_right subset_union_left),
    ←shoulder_avoids (off'.mono_right subset_union_right)] at u
  constructor
  · rintro ⟨p,q⟩
    exact ⟨(w.mp p).resolve_left (fun r => crossW r q),(u.mp q).resolve_left (crossU p)⟩
  rintro ⟨p,q⟩
  exact ⟨w.mpr (.inr p),u.mpr (.inr q)⟩
#print axioms shoulder_avoids
#print axioms four_plain_contacts
end KiwiLean.R404.Triangular.RimRead
