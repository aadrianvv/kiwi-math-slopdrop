import KiwiLean.R412.RootedForest

/-!
# R412 §4: fixed terminals and the expected path union

Edgewise average stretch implies all-pairs stretch. For a fixed list
of terminals, join them in order in each spanning tree. The support
of that walk contains the tree path from each terminal back to the
anchor, by path uniqueness. It therefore includes every counted
ancestor, regardless of the choice of ball radius.
-/

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Finset Markers SimpleGraph

variable {X I : Type*} {G T : SimpleGraph X} {x y a : X} {l : List X}

/-- A walk of exactly the sum of the consecutive distances, covering
every terminal. -/
theorem follow_order (ht : T.Connected) (a : X) (l : List X) :
    ∃ z, ∃ p : T.Walk a z, (p.length : ℝ) = variation T (a::l) ∧
      ∀ x ∈ l, x ∈ p.support := by
  induction l generalizing a with
  | nil => exact ⟨a,.nil,by simp [variation],by simp⟩
  | cons u l ih =>
    obtain ⟨p,hp⟩ := ht.exists_walk_length_eq_dist a u
    obtain ⟨z,q,hq,hw⟩ := ih u
    refine ⟨z,p.append q,?_,?_⟩
    · rw [Walk.length_append,Nat.cast_add,hp,hq,variation]
      rfl
    intro x hx
    apply (p.mem_support_append_iff q).mpr
    rcases List.mem_cons.mp hx with rfl|hh
    · exact .inl p.end_mem_support
    · exact .inr (hw x hh)

theorem ancestor_mem_walk (ht : T.IsTree) {R : ℕ} {u z : X}
    (p : T.Walk a z) (hu : ancestor G T a R x u) (hx : x ∈ p.support) :
    u ∈ p.support := by
  obtain ⟨q,t,hp,_⟩ := hu
  let w := (p.takeUntil x hx).reverse
  have he := (ht.existsUnique_path x a).unique hp w.bypass_isPath
  have hm : u ∈ w.bypass.support := by
    rw [← he]
    exact (q.mem_support_append_iff _).mpr (.inl q.end_mem_support)
  have hw := w.support_bypass_subset_support hm
  rw [show w = (p.takeUntil x hx).reverse from rfl,Walk.support_reverse,List.mem_reverse] at hw
  exact (p.support_takeUntil_prefix_support hx).subset hw

theorem used_tour [Fintype X] (ht : T.IsTree) {S : Finset X} (hl : ∀ x ∈ S, x ∈ l)
    (a : X) (G : SimpleGraph X) (R : ℕ) :
    ((used G T a R S).card : ℝ) ≤ 1 + variation T (a::l) := by
  obtain ⟨_,p,hp,hw⟩ := follow_order ht.connected a l
  have hs : used G T a R S ⊆ p.support.toFinset := by
    intro u hu
    obtain ⟨x,hx,hy⟩ := mem_used.mp hu
    exact List.mem_toFinset.mpr (ancestor_mem_walk ht p hy (hw x (hl x hx)))
  have hh := (card_le_card hs).trans (List.toFinset_card_le _)
  rw [p.length_support] at hh
  rw [← hp,add_comm]
  exact_mod_cast hh

variable [Fintype I] {F : I → SimpleGraph X} {W : ℝ}

structure TreeList (G : SimpleGraph X) (F : I → SimpleGraph X) (W : ℝ) : Prop where
  tree : ∀ i, (F i).IsTree
  sub : ∀ i, F i ≤ G
  edges : ∀ x y, G.Adj x y → ∑ i, gd (F i) x y ≤ Fintype.card I * W

namespace TreeList

variable (H : TreeList G F W)

include H

theorem on_walk (p : G.Walk x y) :
    ∑ i, gd (F i) x y ≤ Fintype.card I * W * p.length := by
  induction p with
  | nil => simp
  | @cons u v z h p ih =>
    apply le_trans (sum_le_sum (s := univ) (fun i _ => gd_tri (H.tree i).connected u v z))
    rw [sum_add_distrib,Walk.length_cons,Nat.cast_succ,mul_add,mul_one,add_comm _ (_ * W)]
    exact add_le_add (H.edges _ _ h) ih

theorem stretch (hg : G.Connected) (x y : X) :
    ∑ i, gd (F i) x y ≤ Fintype.card I * W * gd G x y := by
  obtain ⟨p,hp⟩ := hg.exists_walk_length_eq_dist x y
  have hh := H.on_walk p
  rw [hp] at hh
  exact hh

theorem chain (hg : G.Connected) (a : X) (l : List X) :
    ∑ i, variation (F i) (a::l) ≤ Fintype.card I * W * variation G (a::l) := by
  induction l generalizing a with
  | nil => simp [variation]
  | cons x l ih =>
    have hh (T : SimpleGraph X) :
        variation T (a::x::l) = gd T a x + variation T (x::l) := by rw [variation]
    simp only [hh,sum_add_distrib,mul_add]
    exact add_le_add (H.stretch hg a x) (ih x)

theorem path_union [Fintype X] (hg : G.Connected) {S : Finset X} (hl : ∀ x ∈ S, x ∈ l)
    (a : X) (R : ℕ) :
    ∑ i, ((used G (F i) a R S).card : ℝ) ≤ Fintype.card I * (1 + W*variation G (a::l)) := by
  apply le_trans (sum_le_sum (s := univ) fun i _ => used_tour (H.tree i) hl a G R)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_add,mul_one,← mul_assoc]
  exact add_le_add le_rfl (H.chain hg a l)

end TreeList
end KiwiLean.R412.Routing
