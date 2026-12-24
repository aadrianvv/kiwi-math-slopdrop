import KiwiLean.R404.Dec23GPSMacroRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
theorem macro_room {r R : ℝ} (rp : 0<R) (span : 64≤r*R) :
    2≤macroRadius r R ∧ r*R/32≤(macroRadius r R:ℝ) ∧
      (4/3 + 2*((macroRadius r R+1:ℕ):ℝ))/R<r/2 := by
  have n : 0≤r*R/16 := by linarith
  have H := Nat.floor_le n
  have I := Nat.lt_floor_add_one (r*R/16)
  change (macroRadius r R:ℝ)≤r*R/16 at H
  change r*R/16<(macroRadius r R:ℝ)+1 at I
  refine ⟨by exact_mod_cast (show (2:ℝ)≤macroRadius r R by linarith only [span,I]),by linarith only [span,I],?_⟩
  rw [div_lt_iff₀ rp,Nat.cast_add_one]
  nlinarith only [span,H]

end KiwiLean.R404.Triangular.GPSPlane
