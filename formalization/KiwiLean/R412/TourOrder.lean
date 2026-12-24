import KiwiLean.R412.RoutingMetric

/-!
# R412 §8: shortcutting tours and using the whole ordered bin

Erase repetitions by first visit and discard vertices outside the bin.
The total source distance cannot increase. Any two retained vertices can
be joined for at most this cost once consecutive gaps are installed.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Routing
open Markers

variable {X : Type*} {G : SimpleGraph X} {x y : X} {l m : List X}

/-- Total source length of the ordered list, with no closing gap. -/
def variation (G : SimpleGraph X) : List X → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: t => gd G x y + variation G (y :: t)

theorem variation_nonneg (G : SimpleGraph X) (l : List X) : 0 ≤ variation G l := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    cases l with
    | nil => exact le_rfl
    | cons y l => exact add_nonneg (by unfold gd; positivity : 0 ≤ gd G x y) ih

theorem variation_tail (G : SimpleGraph X) (x : X) (l : List X) :
    variation G l ≤ variation G (x::l) := by
  cases l with
  | nil => exact le_rfl
  | cons y l => exact le_add_of_nonneg_left (by unfold gd; positivity : 0 ≤ gd G x y)

theorem skip (hc : G.Connected) (x y : X) (l : List X) :
    variation G (x::l) ≤ variation G (x::y::l) := by
  cases l with
  | nil => exact variation_nonneg _ _
  | cons z l =>
    rw [variation,variation,variation,← add_assoc]
    exact add_le_add_left (gd_tri hc x y z) _

theorem variation_sublist (hc : G.Connected) (h : l.Sublist m) :
    variation G l ≤ variation G m ∧
    ∀ x, variation G (x::l) ≤ variation G (x::m) := by
  induction h with
  | slnil => exact ⟨le_rfl,fun _ => le_rfl⟩
  | cons z h ih => exact ⟨ih.1.trans (variation_tail G _ _),
      fun x => (ih.2 x).trans (skip hc x z _)⟩
  | cons_cons z h ih => exact ⟨ih.2 z,fun x => add_le_add_right (ih.2 z) (gd G x z)⟩

/-- Deduplication keeps the last occurrence, hence reverse twice. -/
def firstVisits [DecidableEq X] (S : Finset X) (l : List X) :=
  ((l.filter (· ∈ S)).reverse.dedup).reverse

theorem tour_order [DecidableEq X] (hc : G.Connected) (S : Finset X)
    (hcover : ∀ x ∈ S, x ∈ l) :
    (firstVisits S l).Nodup ∧ (∀ x, x ∈ firstVisits S l ↔ x ∈ S) ∧
    variation G (firstVisits S l) ≤ variation G l := by
  refine ⟨by simp [firstVisits,List.nodup_dedup],?_,?_⟩
  · intro x
    simp [firstVisits,and_iff_right_of_imp (hcover x)]
  · have hs : (firstVisits S l).Sublist (l.filter (· ∈ S)) := by
      simpa [firstVisits] using (List.dedup_sublist (l.filter (· ∈ S)).reverse).reverse
    exact (variation_sublist hc (hs.trans List.filter_sublist)).1

def Installed (H : Net X) (G : SimpleGraph X) (l : List X) : Prop :=
  ∀ x y, [x,y] <:+: l → H x y (G.dist x y)

variable {H : Net X}

theorem Installed.restrict (h : Installed H G m) (hm : l <:+: m) : Installed H G l :=
  fun x y hxy => h x y (hxy.trans hm)

theorem Installed.connect (h : Installed H G l) (hx : x ∈ l) (hy : y ∈ l) :
    Within H x y (variation G l) := by
  induction l generalizing x y with
  | nil => simp at hx
  | cons z l ih =>
    have hh := h.restrict (List.infix_cons_iff.mpr (.inr (List.infix_refl l)))
    have hd (u : X) (hu : u ∈ l) : Within H z u (variation G (z::l)) := by
      cases l with
      | nil => simp at hu
      | cons w t =>
        have hb : [z,w] <:+: z::w::t := List.infix_append_left (l₁ := [z,w]) (l₂ := t)
        exact Within.add ⟨_,.step (h _ _ hb),le_rfl⟩ (ih hh (by simp : w ∈ w::t) hu)
    rcases List.mem_cons.mp hx with rfl|hxl <;> rcases List.mem_cons.mp hy with rfl|hyl
    · exact Within.stay (variation_nonneg _ _) _
    · exact hd _ hyl
    · exact (hd _ hxl).symm
    · exact (ih hh hxl hyl).mono (variation_tail _ _ _)

end KiwiLean.R412.Routing
