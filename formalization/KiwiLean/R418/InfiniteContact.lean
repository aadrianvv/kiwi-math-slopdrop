import KiwiLean.R418.FibreTransport
import KiwiLean.R418.CommutatorSwap

/-!
# Every contact fibre of a reduced action is infinite

If one fibre were finite then swapping two indices could exchange
their finite fibres while fixing any finite set outside their union.
There are only finitely many possible restrictions to the union, so one
such exchange extends by the identity to a member of the closed group.
-/

set_option autoImplicit false

namespace KiwiLean.R418.CanonicalLayers

open Finset StronglyMinimalAction

variable {α : Type*} {G : Subgroup (Equiv.Perm α)} {A : Set α} {a b : α}

private theorem finite_swap (closed : finiteAgreementClosure G = G) (red : Reduced G)
    {S : Set α} (small : S.Finite) (ha : a ∈ S)
    (test : ∀ D : Finset α, ∃ g : G, g.val a = b ∧ (∀ t, g.val t ∈ S ↔ t ∈ S) ∧
      ∀ t ∈ D, t ∉ S → g.val t = t) : a = b := by
  classical
  let _ := small.fintype
  let i : S ↪ α := Function.Embedding.subtype _
  let f (p : Equiv.Perm S) := p.viaEmbedding i
  have off (p : Equiv.Perm S) (x : α) (hx : x ∉ S) : f p x = x :=
    p.viaEmbedding_apply_of_notMem i x (by rintro ⟨t,rfl⟩; exact hx t.property)
  have ex : ∃ p : Equiv.Perm S, f p a = b ∧ f p ∈ finiteAgreementClosure G := by
    by_contra! no
    have fail (p : Equiv.Perm S) : ∃ D : Finset α,
        f p a = b → ∀ g : G, ¬∀ x ∈ D, g.val x = f p x := by
      by_cases good : f p a = b
      · have bad : ¬∀ D : Finset α, ∃ g ∈ G, ∀ x ∈ D, g x = f p x := no p good
        push Not at bad
        obtain ⟨D,hD⟩ := bad
        exact ⟨D,fun _ g eq => by
          obtain ⟨x,hx,ne⟩ := hD g.val g.property
          exact ne (eq _ hx)⟩
      · exact ⟨∅,fun h => (good h).elim⟩
    choose D hd using fail
    obtain ⟨g,ab,keep,fix⟩ := test (univ.biUnion D)
    let p : Equiv.Perm S := g.val.subtypePerm keep
    have inside (x : α) (hx : x ∈ S) : f p x = g.val x := p.viaEmbedding_apply i ⟨x,hx⟩
    apply hd p ((inside _ ha).trans ab) g
    intro x hx
    by_cases h : x ∈ S
    · exact (inside _ h).symm
    · exact (fix _ (mem_biUnion.mpr ⟨_,mem_univ _,hx⟩) h).trans (off p x h).symm
  obtain ⟨p,ab,hp⟩ := ex
  rw [closed] at hp
  have fin : {x | f p x ≠ x}.Finite :=
    small.subset fun x h => Classical.byContradiction fun no => h (off p x no)
  exact (no_finite_support closed red ⟨_,hp⟩ fin a).symm.trans ab

variable [Countable α] [Infinite α] [DecidableEq α]

theorem Tame.infinite (H : Tame G) (closed : finiteAgreementClosure G = G) (red : Reduced G)
    (row : Row G A) (ha : a ∈ A) : (fibre G A a).Infinite := by
  classical
  intro small
  obtain ⟨b,hb,out⟩ := row.large.exists_notMem_finset {a}
  have ba : b ≠ a := fun e => out (mem_singleton.mpr e)
  obtain ⟨P,sub,card⟩ := (row.large.sdiff ((Set.finite_singleton b).insert a)).exists_subset_card_eq 4
  let S := fibre G A a ∪ fibre G A b
  have act (D : Finset α) : ∃ g : G, g.val a = b ∧
      (∀ t, g.val t ∈ fibre G A b ↔ t ∈ fibre G A a) ∧
      (∀ t, g.val t ∈ fibre G A a ↔ t ∈ fibre G A b) ∧ ∀ t ∈ D, t ∉ S → g.val t = t := by
    let T := P ∪ D.filter fun t => t ∉ S
    have avoid : ∀ t ∈ T, t ∉ fibre G A a ∧ t ∉ fibre G A b := by
      intro t ht
      rcases mem_union.mp ht with h | h
      · obtain ⟨m,off⟩ := sub h
        exact ⟨H.internal row m (fun e => off (Or.inl e)),
          H.internal row m (fun e => off (Or.inr e))⟩
      · exact not_or.mp (mem_filter.mp h).2
    obtain ⟨g,fg,ab,back⟩ := H.free row ha hb T avoid
    have fp : Fixes G P g := fun t ht => fg t (mem_union_left _ ht)
    have pin : (P : Set α) ⊆ A := fun _ h => (sub h).1
    have fwd := H.move row P card pin ha g fp (ab.symm ▸ hb)
    have rev := H.move row P card pin hb g fp (back.symm ▸ ha)
    rw [ab] at fwd
    rw [back] at rev
    exact ⟨g,ab,fwd,rev,fun t ht off => fg t (mem_union_right _ (mem_filter.mpr ⟨ht,off⟩))⟩
  obtain ⟨g,_,transport,_,_⟩ := act ∅
  have other : (fibre G A b).Finite := by
    apply (small.image g.val).subset
    intro t ht
    obtain ⟨u,rfl⟩ := g.val.surjective t
    exact ⟨u,(transport _).mp ht,rfl⟩
  apply ba
  symm
  apply finite_swap closed red (small.union other) (Or.inl (row.self ha))
  intro D
  obtain ⟨h,ab,fwd,rev,fix⟩ := act D
  exact ⟨h,ab,fun t => (or_congr (rev t) (fwd t)).trans or_comm,fix⟩

#print axioms Tame.infinite

end KiwiLean.R418.CanonicalLayers
