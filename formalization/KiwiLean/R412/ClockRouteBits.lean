import KiwiLean.R412.ShortNet
import KiwiLean.R412.RationalRoutes

/-! # R412: arithmetic on the static chart routes and masks -/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Bump.Exact.Board
open Adaptive
open Adaptive.Short

variable {X L E : Type*} {a b k : ℕ} {d : E → X → X → ℚ} {Z : Board X L E}

theorem parts_sum (hd : ∀ e x y, Short a (d e x y)) {P : Parts X E} (hp : P.n ≤ k)
    (F : Finset (Fin P.n)) :
    Short (totalBits a k) (∑ j ∈ F, d (P.edge j) (P.src j) (P.dst j)) := by
  refine Short.total ?_ (fun _ _ => hd _ _ _)
  exact (card_le_univ F).trans (by rw [Fintype.card_fin]; exact hp)

theorem price_short (hd : ∀ e x y, Short a (d e x y)) {P : Parts X E} (hp : P.n ≤ k) :
    Short (totalBits a k) (price P d) := parts_sum hd hp univ

theorem profile_short (hd : ∀ e x y, Short a (d e x y)) {u : ℚ} (hu : Short b u)
    (x y : X) (hp : ∀ p ∈ Z.routes x y, (Z.parts x y p).n ≤ k) :
    Short (2*(totalBits a k+b)) (Z.profile d u x y) := by
  rw [profile]
  split
  · rw [two_mul]
    exact Short.least _ (fun p h => (price_short hd (hp p h)).divide hu)
  exact Short.zero

#print axioms parts_sum
#print axioms profile_short
end KiwiLean.R412.Bump.Exact.Board
