import KiwiLean.R418.ContactTest

/-!
# Comparing overlapping indiscernible sets

A contact on one row can be tested using auxiliary entries avoiding
any two prescribed fibres on another row, provided the available
entries are infinite. This gives a finite bound on the intersection
of a fibre with a second row that shares four entries with the first.
-/

set_option autoImplicit false

namespace KiwiLean.R418.CanonicalLayers

open Finset StronglyMinimalAction

variable {α : Type*} [Infinite α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    {A B : Set α} {a b : α}

theorem Tame.spare (H : Tame G) (row : Row G A) {W : Set α} (many : W.Nontrivial)
    {T : Set α} (inf : T.Infinite) : ∃ c ∈ W, (T \ fibre G A c).Infinite := by
  obtain ⟨x,hx,y,hy,ne⟩ := many
  by_contra! no
  apply inf
  apply ((no x hx).union (no y hy)).subset
  intro t ht
  by_cases u : t ∈ fibre G A x
  · exact Or.inr ⟨ht,fun v => ne (H.unique row u v)⟩
  · exact Or.inl ⟨ht,u⟩

theorem Tame.internal (H : Tame G) (row : Row G A) {t : α} (ht : t ∈ A)
    (ne : t ≠ a) : t ∉ fibre G A a := fun h => ne (H.unique row (row.self ht) h)

variable [Countable α]

theorem Tame.finite_inter (H : Tame G) (left : Row G A) (right : Row G B)
    (ha : a ∈ A ∩ B) (hb : b ∈ A ∩ B) (ne : b ≠ a)
    (many : ((A ∩ B) \ {a,b}).Nontrivial) : (A ∩ fibre G B a).Finite := by
  classical
  by_contra inf
  have large : (A ∩ fibre G B a).Infinite := inf
  obtain ⟨c,⟨hc,off⟩,free⟩ := H.spare left many right.large
  have ca : c ≠ a := fun e => off (Or.inl e)
  have cb : c ≠ b := fun e => off (Or.inr e)
  obtain ⟨y,⟨⟨ya,yb⟩,out⟩,room⟩ := H.spare left
    (large.sdiff (Set.finite_singleton a)).nontrivial free
  have ya' : y ≠ a := out
  have yb' : y ≠ b := fun e => H.internal right hb.2 ne (e ▸ yb)
  let W := ((B \ fibre G A c) \ fibre G A y) \ ({a,b} : Set α)
  have sub : W ⊆ B := fun _ h => h.1.1.1
  obtain ⟨D,inW,test⟩ := H.contact_test right yb hb.2 ne sub
    (room.sdiff ((Set.finite_singleton _).insert _))
  have avoid : ∀ t ∈ insert a (insert b D), t ∉ fibre G A y ∧ t ∉ fibre G A c := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact ⟨H.internal left ha.1 ya'.symm,H.internal left ha.1 ca.symm⟩
    rcases mem_insert.mp ht with rfl | ht
    · exact ⟨H.internal left hb.1 yb'.symm,H.internal left hb.1 cb.symm⟩
    exact ⟨(inW t ht).1.2,(inW t ht).1.1.2⟩
  obtain ⟨g,fg,gy,_⟩ := H.free left ya hc.1 _ avoid
  have avoid' : ∀ t ∈ insert c D, t ∉ fibre G B a ∧ t ∉ fibre G B b := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact ⟨H.internal right hc.2 ca,H.internal right hc.2 cb⟩
    have mem := inW t ht
    exact ⟨H.internal right (sub mem) (fun e => mem.2 (Or.inl e)),
      H.internal right (sub mem) (fun e => mem.2 (Or.inr e))⟩
  obtain ⟨h,fh,ab,_⟩ := H.free right ha.2 hb.2 _ avoid'
  apply test (g⁻¹*h*g)
  · intro t ht
    change g.val.symm (h.val (g.val t)) = t
    have ft := fg t (mem_insert_of_mem (mem_insert_of_mem ht))
    rw [ft,fh _ (mem_insert_of_mem ht),g.val.symm_apply_eq]
    exact ft.symm
  · change g.val.symm (h.val (g.val y)) = y
    rw [gy,fh _ (mem_insert_self _ _),g.val.symm_apply_eq]
    exact gy.symm
  · change g.val.symm (h.val (g.val a)) = b
    rw [fg _ (mem_insert_self _ _),ab,g.val.symm_apply_eq]
    exact (fg _ (mem_insert_of_mem (mem_insert_self _ _))).symm

#print axioms Tame.finite_inter

end KiwiLean.R418.CanonicalLayers
