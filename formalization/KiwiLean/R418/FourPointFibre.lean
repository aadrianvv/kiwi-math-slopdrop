import KiwiLean.R418.ContactOverlap

/-!
# Four common entries determine a fibre

Two infinite indiscernible sets sharing four points give exactly the
same contact fibre at every shared point. Thus a fibre has a bounded
finite set of real parameters, independent of all witness lengths.
-/

set_option autoImplicit false

namespace KiwiLean.R418.CanonicalLayers

open Finset StronglyMinimalAction

variable {α : Type*} [Countable α] [Infinite α] [DecidableEq α]
    {G : Subgroup (Equiv.Perm α)} {A B : Set α} {a : α}

omit [Countable α] [Infinite α] in
private theorem enough (S : Finset α) (card : S.card = 4) (sub : (S : Set α) ⊆ A)
    (a b : α) : (A \ {a,b}).Nontrivial := by
  have bound : ({a,b} : Finset α).card ≤ 2 :=
    (card_insert_le _ _).trans (by rw [card_singleton])
  have ge := card_le_card_sdiff_add_card (s := S) (t := {a,b})
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (S \ {a,b}).card by omega)
  have incl (t) (ht : t ∈ S \ {a,b}) : t ∈ A \ {a,b} := by
    obtain ⟨m,off⟩ := mem_sdiff.mp ht
    exact ⟨sub m,by simpa using off⟩
  exact ⟨x,incl _ hx,y,incl _ hy,ne⟩

private theorem four_le (H : Tame G) (left : Row G A) (right : Row G B)
    (S : Finset α) (card : S.card = 4) (sub : (S : Set α) ⊆ A ∩ B)
    (ha : a ∈ A ∩ B) : fibre G A a ⊆ fibre G B a := by
  intro y hy
  by_contra no
  have spare : ∃ c, ∀ b, b ≠ c → y ∉ fibre G B b := by
    by_cases ok : SetIndiscernible G B {y}
    · exact ⟨a,fun _ _ h => h.2.1 ok⟩
    obtain ⟨c,hc⟩ := H.break right ok
    exact ⟨c,fun b ne h => ne (H.unique right h hc)⟩
  obtain ⟨c,safe⟩ := spare
  obtain ⟨b,⟨hb,off⟩⟩ := (enough S card sub a c).nonempty
  have ba : b ≠ a := fun e => off (Or.inl e)
  have bc : b ≠ c := fun e => off (Or.inr e)
  have fa := H.finite_inter left right ha hb ba (enough S card sub a b)
  have fb := H.finite_inter left right hb ha ba.symm (enough S card sub b a)
  obtain ⟨D,inD,test⟩ := H.contact_test left hy hb.1 ba Set.sdiff_subset
    (left.large.sdiff (fa.union fb))
  have avoid : ∀ t ∈ insert y D, t ∉ fibre G B a ∧ t ∉ fibre G B b := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact ⟨no,safe _ bc⟩
    obtain ⟨mem,out⟩ := inD _ ht
    exact ⟨fun h => out (Or.inl ⟨mem,h⟩),fun h => out (Or.inr ⟨mem,h⟩)⟩
  obtain ⟨g,fg,ab,_⟩ := H.free right ha.2 hb.2 _ avoid
  exact test g (fixes_of_subset G fg (subset_insert _ _)) (fg _ (mem_insert_self _ _)) ab

theorem Tame.four (H : Tame G) (left : Row G A) (right : Row G B)
    (S : Finset α) (card : S.card = 4) (sub : (S : Set α) ⊆ A ∩ B)
    (ha : a ∈ A ∩ B) : fibre G A a = fibre G B a :=
  Set.Subset.antisymm (four_le H left right S card sub ha)
    (four_le H right left S card (fun _ m => (sub m).symm) ha.symm)

#print axioms Tame.four

end KiwiLean.R418.CanonicalLayers
