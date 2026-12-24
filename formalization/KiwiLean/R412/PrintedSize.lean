import KiwiLean.R412.PrintGaps

/-!
# R412: the output is a short integral description

This bound applies to each of the named pieces separately. It
counts vertices in its path and bounds all the assigned lengths,
with no dependence on the coordinates or temporary distortion.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Routing
open Markers

namespace Frame

variable {X E F A : Type*}

def Bounded (Z : Frame X F) (N : ℕ) :=
  ∀ g, (Z.path g).length ≤ N+2 ∧ ∀ n ∈ Z.lengths g, 0 < n ∧ n ≤ N

private theorem zip_cap {N : ℕ} (f : X → X → ℕ) (h : ∀ x y, f x y ≤ N)
    (l r : List X) (n : ℕ) (hn : n ∈ List.zipWith f l r) : n ≤ N := by
  induction l generalizing r with
  | nil => simp at hn
  | cons a l ih =>
    cases r with
    | nil => simp at hn
    | cons b r =>
      change n ∈ f a b :: List.zipWith f l r at hn
      rcases List.mem_cons.mp hn with rfl|hs
      · exact h a b
      exact ih r hs

theorem size [Fintype X] [DecidableEq F] (o : List E) (piece : E → F)
    (src dst : F → X ⊕ A) (internal : E → Bool) (G : SimpleGraph X) (hg : G.Connected)
    (n : ℕ) (hn : n ≤ Fintype.card X) (order : E → List X)
    (hd : ∀ e, (order e).Nodup)
    (hp : Positive (render o piece src dst internal G.dist n order).net) :
    (render o piece src dst internal G.dist n order).Bounded (Fintype.card X) := by
  intro g
  constructor
  · simp only [render]
    split
    next e _ =>
      have hh := (hd e).length_le_card
      rw [List.length_append,List.length_map]
      split <;> simp only [List.length_nil,List.length_cons] <;> omega
    simp
  intro b hb
  refine ⟨lengths_pos _ hp g _ hb,zip_cap _ ?_ _ _ _ hb⟩
  intro x y
  simp only [render]
  split
  · cases x with
    | inr _ => exact hn
    | inl x =>
      cases y with
      | inr _ => exact hn
      | inl y =>
        obtain ⟨p,h⟩ := (hg x y).exists_walk_length_eq_dist
        change G.dist x y ≤ _
        exact h ▸ (p.isPath_of_length_eq_dist h).length_lt.le
  exact hn

#print axioms size
end Frame
end KiwiLean.R412.Routing
