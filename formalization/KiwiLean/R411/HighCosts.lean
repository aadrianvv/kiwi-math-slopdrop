import Mathlib.Data.Fin.Fin2
import Mathlib.Tactic.NormNum

/-! R411. The high-order collar has a fixed maximal width 0.34 and
a test point at distance 0.12. Round the reciprocal costs upwards
in thousandths. The integer comparison tests the whole order range
for a given degree at once. -/
namespace KiwiLean.R411.HighTable
set_option autoImplicit false

def cost (n i : ℕ) :=
  1000000*n^2 / (120*n^2 + min (340*n^2) (4400*i^2)) + 1

def total (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => total n m + cost n m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem costs : ∀ i : Fin 83, 21 * total (17+i.val) (17+i.val) < 70000 * (17+i.val) := by
  decide +kernel

#print axioms costs
end KiwiLean.R411.HighTable
