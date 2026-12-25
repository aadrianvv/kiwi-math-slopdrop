import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! # Uniform outer lattice collar for any tile touching the round core -/
namespace KiwiLean.R404.RingTransfer
theorem touched_radius (i : ℕ) {x y R N s : ℝ} (sp : 0 < s) (one : 1 ≤ s*N)
    (hi : R ≤ 2*N) (z : (i:ℝ) ≤ 2*x) (d : x ≤ y+1) (close : y < 20*s*R) :
    i ≤ ⌊82*s*N⌋₊ := by
  apply Nat.le_floor
  linarith only [z,d,close,one,mul_le_mul_of_nonneg_left hi sp.le]

#print axioms touched_radius
end KiwiLean.R404.RingTransfer

