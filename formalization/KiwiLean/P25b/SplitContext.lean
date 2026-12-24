import KiwiLean.P25b.Extensions

/-! R408 §5. Split a concatenation of three contexts with the
same idempotent transfer. The whole first block goes above and
the whole last block below, with the placement valid simultaneously
for every length of the future input. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a
set_option autoImplicit false

variable {α : Type*} {G H : GroupOn α} {S T : Set α} {d e f g h : α → α}
    {F W A B : Finset α}

theorem Agree.range (a : Agree H S f (g ∘ f)) : Agree H (f '' S) id g := by
  classical
  intro V hv
  choose z hz eq using (fun i : V => hv i.property)
  obtain ⟨p,hp,w⟩ := a (univ.image z) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hz i)
  refine ⟨p,hp,?_⟩
  intro x hx
  let i : V := ⟨x,hx⟩
  have t := w _ (mem_image_of_mem z (mem_univ i))
  rwa [Function.comp_apply,eq i] at t

/-- All maps in a block are equal on every finite colour set. -/
structure Same (G : GroupOn α) (S : Set α) (e f : α → α) : Prop where
  stable : Set.MapsTo f S S
  agree : Agree G S e f

namespace Loop
variable (p : Loop G F W S e)
include p

theorem self : Same (strong G F) S e e := ⟨p.stable,Agree.refl _ _ _⟩

theorem mul (a : Same (strong G F) S e f) (b : Same (strong G F) S e g) :
    Same (strong G F) S e (f ∘ g) := by
  have lift := (p.lift.map b.agree p.stable b.stable).weaken
    (show guard (strong G F) W ≤ strong G F from fun _ z => z.1)
  exact ⟨a.stable.comp b.stable,p.idem.trans (lift.trans (a.agree.input b.stable))⟩

theorem start (a : Same (strong G F) S e f) (b : Same (strong G F) S e g)
    (c : Same (strong G F) S e h) (eq : e = f ∘ g ∘ h)
    (lift : Lifts (strong G F) (guard (strong G F) A) S f)
    (last : (B : Set α) ⊆ (f ∘ g) '' S) : Placed G F S e A B := by
  have u := p.mul (p.mul b c) (p.mul p.self (p.mul a b))
  have v := lift.map (b.agree.symm.trans u.agree) b.stable u.stable
  have w : Agree (guard (strong G F) A) S (f ∘ g) ((e ∘ e) ∘ (f ∘ g)) := by
    rw [eq] at v ⊢
    exact v
  apply w.range.mono
  apply Set.union_subset last
  rintro z ⟨y,hy,rfl⟩
  exact ⟨h y,c.stable hy,congrFun eq.symm _⟩

variable [Infinite α] [Countable α] [DecidableEq α]

theorem complete (laws : TupleLaws G) (cl : Closed G) (o : ∀ n, Finite (TupleOrbits G α n))
    (aw : A ⊆ W) (bw : B ⊆ W) (dis : Disjoint A B) (ok : Placed G F S e A B) :
    ∃ U V : Finset α, W = U ∪ V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V ∧ Placed G F S e U V := by
  have aux (T : Finset α) (tw : T ⊆ W) (ad : Disjoint T A) (bd : Disjoint T B) :
      ∃ U V : Finset α, T ∪ (A ∪ B) = U ∪ V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V ∧
        Placed G F S e U V := by
    induction T using Finset.induction_on generalizing A B with
    | empty => exact ⟨A,B,empty_union _,Subset.rfl,Subset.rfl,dis,ok⟩
    | @insert x T hx ih =>
      have xw := tw (mem_insert_self ..)
      have xa := disjoint_left.mp ad (mem_insert_self ..)
      have xb := disjoint_left.mp bd (mem_insert_self ..)
      have wd : T ⊆ W := (subset_insert _ _).trans tw
      have ta := disjoint_of_subset_left (subset_insert x T) ad
      have tb := disjoint_of_subset_left (subset_insert x T) bd
      rcases p.extend laws cl o aw bw xw ok with h|h
      · obtain ⟨U,V,eq,s,t,d',r⟩ := ih aw (insert_subset xw bw)
          (disjoint_insert_right.mpr ⟨xa,dis⟩) h wd ta (disjoint_insert_right.mpr ⟨hx,tb⟩)
        exact ⟨U,V,by simpa only [union_insert,insert_union] using eq,
          s,(subset_insert _ _).trans t,d',r⟩
      obtain ⟨U,V,eq,s,t,d',r⟩ := ih (insert_subset xw aw) bw
        (disjoint_insert_left.mpr ⟨xb,dis⟩) h wd (disjoint_insert_right.mpr ⟨hx,ta⟩) tb
      exact ⟨U,V,by simpa only [union_insert,insert_union] using eq,
        (subset_insert _ _).trans s,t,d',r⟩
  have dis' : Disjoint (W \ (A ∪ B)) (A ∪ B) := sdiff_disjoint
  obtain ⟨U,V,eq,s,t,d,r⟩ := aux (W \ (A ∪ B)) sdiff_subset
    (disjoint_of_subset_right subset_union_left dis') (disjoint_of_subset_right subset_union_right dis')
  exact ⟨U,V,by rwa [sdiff_union_of_subset (union_subset aw bw)] at eq,s,t,d,r⟩

/-- The good full assignment of R408 §5, in actual ambient coordinates. -/
theorem split (laws : TupleLaws G) (cl : Closed G) (o : ∀ n, Finite (TupleOrbits G α n))
    (a : Same (strong G F) S e f) (b : Same (strong G F) S e g)
    (c : Same (strong G F) S e h) (eq : e = f ∘ g ∘ h)
    (lift : Lifts (strong G F) (guard (strong G F) A) S f)
    (last : (B : Set α) ⊆ (f ∘ g) '' S)
    (aw : A ⊆ W) (bw : B ⊆ W) (dis : Disjoint A B) :
    ∃ U V : Finset α, W = U ∪ V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V ∧ Placed G F S e U V :=
  p.complete laws cl o aw bw dis (p.start a b c eq lift last)

end Loop
#print axioms Loop.split
end KiwiLean.P25b
