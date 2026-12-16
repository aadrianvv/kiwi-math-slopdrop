import KiwiLean.R412.TourOrder

/-!
# R412 §8: growing an ordered tour with charged links

A cut invariant suffices: for every proper visited set there is a new
vertex whose attachment is covered by its individual budget. Insert
a two-step excursion at any old visit. Shortcutting this doubled tour
gives the requested first-visit order on the selected subset.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Routing
open Markers Finset

variable {X : Type*} (G : SimpleGraph X) {x y : X}

private theorem vstep (u v : X) (r : List X) : variation G (u::v::r) =
    gd G u v + variation G (v::r) := by rw [variation]

theorem round_trip (l r : List X) (x y : X) :
    variation G (l ++ x::y::x::r) = variation G (l ++ x::r) + 2*gd G x y := by
  induction l with
  | nil =>
    simp only [List.nil_append]
    rw [variation,variation,gd_sym G y x]
    ring
  | cons u l ih =>
    cases l with
    | nil =>
      simp only [List.cons_append,List.nil_append] at ih ⊢
      rw [vstep G u x (y::x::r),vstep G u x r,ih,add_assoc]
    | cons v l =>
      simp only [List.cons_append] at ih ⊢
      rw [vstep G u v (l++x::y::x::r),vstep G u v (l++x::r),ih,add_assoc]

theorem attach {l : List X} (hx : x ∈ l) (y : X) :
    ∃ m : List X, y ∈ m ∧ (∀ z ∈ l, z ∈ m) ∧
      variation G m = variation G l + 2*gd G x y := by
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp hx
  refine ⟨p ++ x::y::x::q,by simp,?_,round_trip G p q x y⟩
  intro z hz
  simp only [List.mem_append,List.mem_cons] at hz ⊢
  aesop

variable [DecidableEq X] {G} {a : X} {A S : Finset X} {cost : X → ℝ}

/-- The anchor a need not occur in the charged set. -/
def Attaches (G : SimpleGraph X) (a : X) (A : Finset X) (cost : X → ℝ) :=
  ∀ B ⊆ A, B.card < A.card → ∃ x ∈ A, x ∉ B ∧ ∃ y ∈ insert a B, gd G y x ≤ cost x

theorem Attaches.grow (h : Attaches G a A cost) (n : ℕ) (hn : n ≤ A.card) :
    ∃ B ⊆ A, B.card = n ∧ ∃ l : List X, a ∈ l ∧
      (∀ z ∈ B, z ∈ l) ∧ variation G l ≤ 2*∑ x ∈ B, cost x := by
  induction n with
  | zero => exact ⟨∅,empty_subset _,rfl,[a],by simp,by simp,by simp [variation]⟩
  | succ n ih =>
    obtain ⟨B,hB,hc,l,ha,hl,hv⟩ := ih (by omega)
    obtain ⟨x,hx,hx',y,hy,hxy⟩ := h B hB (by omega)
    have hy' : y ∈ l := (mem_insert.mp hy).elim (fun he => he.symm ▸ ha) (hl y)
    obtain ⟨m,hm,hlm,hm'⟩ := attach G hy' x
    refine ⟨insert x B,insert_subset hx hB,by rw [card_insert_of_notMem hx',hc],
      m,hlm _ ha,?_,?_⟩
    · intro z hz
      exact (mem_insert.mp hz).elim (fun he => he.symm ▸ hm) (fun hh => hlm z (hl z hh))
    · rw [sum_insert hx']
      linarith

theorem Attaches.order (h : Attaches G a A cost) (hc : G.Connected) (hs : S ⊆ A) :
    ∃ l : List X, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧ variation G l ≤ 2*∑ x ∈ A, cost x := by
  obtain ⟨B,hB,hcard,l,_,hl,hv⟩ := h.grow _ le_rfl
  have he := eq_of_subset_of_card_le hB hcard.ge
  subst B
  obtain ⟨hn,hm,hc⟩ := tour_order (l := l) hc S fun z hz => hl z (hs hz)
  exact ⟨_,hn,hm,hc.trans hv⟩

end KiwiLean.R412.Routing
