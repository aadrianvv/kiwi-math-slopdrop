import KiwiLean.R412.RationalTerminal
import KiwiLean.R412.RandomTableBudget

/-! # R412: arithmetic of the terminal minimax table -/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000
namespace KiwiLean.R412.Bump.Exact
open Adaptive Adaptive.Short

namespace Board

theorem joint_short {X L E J : Type*} [Fintype J] [Nonempty J] {Z : Board X L E}
    {a b k h : ℕ} {d : J → E → X → X → ℚ} {u : ℚ} {old : X → X → ℚ}
    (hd : ∀ i e x y, Short a (d i e x y)) (hu : Short b u) (x y : X)
    (ho : Short h (old x y)) (hp : ∀ p ∈ Z.routes x y, (Z.parts x y p).n ≤ k) :
    Short (h+2*(totalBits a k+b)) (Z.joint d u old x y) := by
  rw [joint]
  refine Short.larger (ho.mono (Nat.le_add_right ..)) ?_
  split
  · rw [two_mul]
    refine Short.mono ?_ (Nat.le_add_left ..)
    exact Short.least _ (fun p h => Short.greatest _ (fun i _ =>
      (price_short (hd i) (hp p h)).divide hu))
  exact Short.zero

end Board

namespace Tables

variable {X I L E : Type*} [DecidableEq X] {m M N a b w r k : ℕ} {n : E → ℕ}
    {T : Tables X I L E N m n} {D : ℚ} {raw : E → X → ℚ} {y : Point m}

def radialBits (a : ℕ) := diffBits (8*a+11)

omit [DecidableEq X] in
theorem radius_short (T : Tables X I L E N m n) (hD : Short a D) (ht : ∀ e x, Short a (raw e x))
    (e : E) (x : X) : Short (8*a+11) (T.radius D raw e x) := by
  have h₁ : Short 5 10 := by norm_num [Short]
  have h₂ : Short 5 20 := by norm_num [Short]
  exact Short.smaller
    (Short.larger Short.zero (((ht e x).divide hD).minus h₁ |>.mono (by omega)))
    (Short.larger Short.zero (((ht e _).divide hD).minus h₂ |>.mono (by omega)))

def arrayBits (M a b w l r : ℕ) := radialBits a + peakBits M b w l r

theorem StaticBits.vector_short (H : T.StaticBits b r k) (hD : Short a D)
    (ht : ∀ e x, Short a (raw e x)) (hy : ∀ i, Short w (y i)) (M : ℕ)
    (i : Option (Fin (N+1))) (e : E) (x z : X) :
    Short (arrayBits M a b w T.labels.labels.card r) (T.vector M D raw y i e x z) := by
  cases i with
  | none =>
    exact (((T.radius_short hD ht e x).minus (T.radius_short hD ht e z)).abs).mono
      (Nat.le_add_right (radialBits a) _)
  | some j => exact (H.normalized_short hy M j e x z).mono (Nat.le_add_left ..)

variable [Fintype X]

def terminalBits (v M N m a b w l r k : ℕ) :=
  Kit.metricBits v M N m l (kitBits M b w l r k) + 2*(totalBits (arrayBits M a b w l r) k+b)

theorem StaticBits.terminal_short (H : T.StaticBits b r k) (hD : Short a D)
    (ht : ∀ e x, Short a (raw e x)) (hy : ∀ i, Short w (y i))
    {x : X} {hm : 0 < M} {t : ℕ} {p : Kit.Script X M N t} {s : Stage X M}
    (hs : (T.kit M y).full x hm p = some s) (u v : X) :
    Short (terminalBits (Fintype.card X) M N m a b w T.labels.labels.card r k)
      (T.terminal D raw y s u v) := by
  rw [terminal,square_eq H.cover]
  exact Board.joint_short (H.vector_short hD ht hy M) H.param u v
    ((H.kit_input hy M).prefix_short le_rfl hs u v) (H.parts u v)

#print axioms Board.joint_short
#print axioms StaticBits.terminal_short
end Tables
end KiwiLean.R412.Bump.Exact
