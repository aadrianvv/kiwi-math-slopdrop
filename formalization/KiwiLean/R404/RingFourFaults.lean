import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! # Four-fault bound, evaluated before importing any chart or lattice geometry -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
theorem four_faults_lt {x : Fin 4 → ℝ} {ep : ℝ} (pos : 0<ep) (price : ∀ i, x i < ep/8) : ∑ i, x i < ep := by
  calc
    _ ≤ ∑ _ : Fin 4, ep/8 := Finset.sum_le_sum fun i _ => (price i).le
    _ < ep := by simp; linarith only [pos]
theorem quarter_lt_one : (1:ℝ)/4<1 := by norm_num
theorem eight_pos : (0:ℝ)<8 := by norm_num
#print axioms four_faults_lt
end KiwiLean.R404.RingTransfer
