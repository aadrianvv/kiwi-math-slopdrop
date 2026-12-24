import KiwiLean.R412.TourOrder

/-!
# R412: the executable scan and insertion step

Scan the flat ordered list of pairs. Take an actual minimizing
pair; ties leave the incumbent unchanged. Insert the new vertex
immediately after the selected old vertex. No doubled graph walk
is materialized, not even when two distances coincide.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Routing.Greedy
open Markers

variable {X : Type*} (d : X → X → ℕ)

def least (p : X × X) : List (X × X) → X × X
  | [] => p
  | q :: l => least (if d q.1 q.2 < d p.1 p.2 then q else p) l

theorem least_spec (p : X × X) (l : List (X × X)) :
    let r := least d p l
    r ∈ p::l ∧ ∀ q ∈ p::l, d r.1 r.2 ≤ d q.1 q.2 := by
  induction l generalizing p with
  | nil => simp [least]
  | cons q l ih =>
    simp only [least]
    split
    next h =>
      obtain ⟨hm,hb⟩ := ih q
      exact ⟨List.mem_cons_of_mem _ hm,fun s hs => (List.mem_cons.mp hs).elim
        (fun he => he.symm ▸ (hb q (by simp)).trans h.le) (hb s)⟩
    next h =>
      obtain ⟨hm,hb⟩ := ih p
      refine ⟨by simp only [List.mem_cons] at hm ⊢; tauto,?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl|hs
      · exact hb _ (by simp)
      rcases List.mem_cons.mp hs with rfl|hs
      · exact (hb p (by simp)).trans (not_lt.mp h)
      exact hb _ (List.mem_cons_of_mem _ hs)

variable [DecidableEq X]

def place (x y : X) : List X → List X
  | [] => [y]
  | a::r => a :: if a = x then y::r else place x y r

theorem place_perm (x y : X) (l : List X) : (place x y l).Perm (y::l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons u l ih =>
    rw [place]
    split
    · exact .swap _ _ _
    exact (ih.cons _).trans (.swap _ _ _)

variable {G : SimpleGraph X} (hc : G.Connected)

include hc

omit [DecidableEq X] in
lemma detour (x y : X) (l : List X) :
    variation G (x::y::l) ≤ variation G (x::l) + 2*gd G x y := by
  cases l with
  | nil =>
    simp only [variation]
    linarith [show 0 ≤ gd G x y by unfold gd; positivity]
  | cons z l =>
    rw [variation,variation,variation]
    linarith [gd_tri hc y x z,gd_sym G y x]

lemma place_cost (x y : X) (l : List X) (h : x ∈ l) :
    variation G (place x y l) ≤ variation G l + 2*gd G x y ∧
      ∀ a, variation G (a::place x y l) ≤ variation G (a::l) + 2*gd G x y := by
  induction l with
  | nil => contradiction
  | cons u l ih =>
    rw [place]
    have hh : variation G (u::(if u = x then y::l else place x y l)) ≤
        variation G (u::l) + 2*gd G x y := by
      split
      next he => subst u; exact detour hc x y l
      next he => exact (ih ((List.mem_cons.mp h).resolve_left (Ne.symm he))).2 u
    refine ⟨hh,fun a => ?_⟩
    rw [variation,variation,add_assoc]
    exact add_le_add_right hh _

#print axioms least_spec
#print axioms place_cost
end KiwiLean.R412.Routing.Greedy
