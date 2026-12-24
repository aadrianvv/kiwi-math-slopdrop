import KiwiLean.R412.DoubledTour
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# R412 §8: attaching the boundary-rooted forest components

Retain the set of all used ancestors. From each component not already
attached to the anchor, take one bin representative. Its path towards
the boundary root pays the direct trip to the anchor. Distinct such
charges use disjoint paths. The forest itself need not be optimal.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Routing
open Finset Markers

variable {X : Type*} [DecidableEq X] {G : SimpleGraph X} {A S : Finset X} {a : X}

private theorem first_exit {x y : X} (w : G.Walk x y) (B : Finset X)
    (hx : x ∈ B) (hy : y ∉ B) :
    ∃ z ∈ w.support, z ∉ B ∧ ∃ u ∈ B, G.Adj u z := by
  induction w with
  | nil => exact (hy hx).elim
  | @cons u v y huv p ih =>
    rw [SimpleGraph.Walk.support_cons]
    by_cases h : v ∈ B
    · obtain ⟨z,hz,hz',hh⟩ := ih h hy
      exact ⟨z,List.mem_cons_of_mem u hz,hz',hh⟩
    exact ⟨v,List.mem_cons_of_mem u p.start_mem_support,h,u,hx,huv⟩

/-- S consists of the members of one bin and A consists of their
ancestors (including themselves). A pin is a chosen member of a
component rooted at the outer boundary of the ball. -/
structure Forest (G : SimpleGraph X) (a : X) (A S : Finset X) where
  pins : Finset X
  path : X → Finset X
  members : S ⊆ A
  chosen : pins ⊆ S
  reach : ∀ x ∈ A, ∃ z ∈ insert a pins, ∃ w : G.Walk z x,
    ∀ u ∈ w.support, u ∈ insert a A
  boundary : ∀ z ∈ pins, ∃ r, ∃ w : G.Walk z r, w.IsPath ∧
    w.support.toFinset = path z ∧ path z ⊆ A ∧ 2*gd G a z ≤ gd G a r
  disjoint : (pins : Set X).PairwiseDisjoint path

namespace Forest

variable (F : Forest G a A S)

def cost (x : X) : ℝ := 1 + if x ∈ F.pins then gd G a x else 0

theorem unit (x : X) : 1 ≤ F.cost x := by
  unfold cost
  split
  · exact le_add_of_nonneg_right (by unfold gd; positivity)
  · simp

theorem connects : Attaches G a A F.cost := by
  intro B _ hB
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card hB
  by_cases hxa : x = a
  · subst x
    exact ⟨a,hx,hx',a,mem_insert_self _ _,by linarith [F.unit a,gd_self G a]⟩
  obtain ⟨z,hz,w,hw⟩ := F.reach x hx
  by_cases h : z ∈ insert a B
  · have hn : x ∉ insert a B := by simp [hx',hxa]
    obtain ⟨u,hu,hu',v,hv,hvu⟩ := first_exit w _ h hn
    obtain ⟨hna,hnB⟩ := not_or.mp (mt mem_insert.mpr hu')
    exact ⟨u,(mem_insert.mp (hw u hu)).resolve_left hna,hnB,v,hv,(gd_adj hvu).le.trans (F.unit u)⟩
  have hh : z ∈ F.pins := (mem_insert.mp hz).resolve_left fun he =>
    h (mem_insert.mpr (.inl he))
  refine ⟨z,F.members (F.chosen hh),fun hb => h (mem_insert_of_mem hb),a,mem_insert_self _ _,?_⟩
  unfold cost
  rw [ite_eq_left hh]
  linarith

theorem boundary_payment (hc : G.Connected) :
    ∑ z ∈ F.pins, gd G a z ≤ (A.card : ℝ) := by
  have hu : F.pins.biUnion F.path ⊆ A := by
    intro x hx
    obtain ⟨z,hz,hx⟩ := mem_biUnion.mp hx
    obtain ⟨_,_,_,_,hs,_⟩ := F.boundary z hz
    exact hs hx
  calc
    _ ≤ ∑ z ∈ F.pins, ((F.path z).card : ℝ) := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨r,w,hw,hp,_,hr⟩ := F.boundary z hz
      have hl : gd G z r ≤ w.length := Nat.cast_le.mpr (SimpleGraph.dist_le w)
      rw [← hp,List.toFinset_card_of_nodup hw.support_nodup,w.length_support,Nat.cast_succ]
      linarith [gd_tri hc a z r]
    _ = ((F.pins.biUnion F.path).card : ℝ) := by
      rw [card_biUnion F.disjoint,Nat.cast_sum]
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hu)

theorem budget (hc : G.Connected) : ∑ x ∈ A, F.cost x ≤ 2*A.card := by
  have hs : F.pins ⊆ A := F.chosen.trans F.members
  unfold cost
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr hs]
  linarith [F.boundary_payment hc]

include F in
theorem order (hc : G.Connected) :
    ∃ l : List X, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧ variation G l ≤ 4*A.card := by
  obtain ⟨l,hl,hS,hv⟩ := F.connects.order hc F.members
  exact ⟨l,hl,hS,by linarith [F.budget hc]⟩

end Forest
end KiwiLean.R412.Routing
