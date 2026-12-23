import KiwiLean.S0696.Orientability
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace KiwiLean.S0696

noncomputable section

lemma s0696_euler_genus_algebra (L d : ℝ) :
    (2 - (3 * L - 3 * L * d + 2 * L * d)) / 2 = 1 + (1 / 2 : ℝ) * L * (d - 3) := by
  ring

lemma s0696_genus_factorial_formula (D : ℕ) (hD : 3 ≤ D) :
    let L : ℝ := (((2 * D + 1) ^ (D - 1) : ℕ) : ℝ)
    let d : ℝ := ((deletedGrayVectors D).length : ℝ)
    (2 - (3 * L - 3 * L * d + 2 * L * d)) / 2 =
      1 + (1 / 2 : ℝ) * L * ((D.factorial : ℝ) - 4) := by
  dsimp
  have hfac : 1 ≤ D.factorial := Nat.factorial_pos D
  rw [s0696_euler_genus_algebra]
  have hlen := length_deletedGrayVectors D hD
  rw [hlen, Nat.cast_sub hfac, Nat.cast_one]
  ring

end

end KiwiLean.S0696
