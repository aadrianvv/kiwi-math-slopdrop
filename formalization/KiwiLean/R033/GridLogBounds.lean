import KiwiLean.R033.JumpEntropy
import KiwiLean.R033.SechGridCompare
import KiwiLean.R033.SechShortRatio

/-! Logarithmic price comparisons for an even grid and its two extra boundary sites. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem grid_survival_le (G : PathLaw stationary) (n : ℕ) {h : ℝ} (hp : 0 < h) :
    survival G.samples G.μ (((n:ℝ)+2)*h) ≤ sechGridPrice G (n+2) h := by
  refine measureReal_mono ?_
  intro w hw i
  exact hw (i.val*h) ⟨by positivity, mul_le_mul_of_nonneg_right
    (by exact_mod_cast i.isLt.le) hp.le⟩

theorem grid_price_pos (G : PathLaw stationary) (n : ℕ) {h : ℝ} (hp : 0 < h) :
    0 < sechGridPrice G (n+2) h :=
  (sech_survival_pos G (by positivity : 0 ≤ ((n:ℝ)+2)*h)).trans_le (grid_survival_le G n hp)

theorem grid_log_bounds (G : PathLaw stationary) {n : ℕ} (np : 0 < n) (ne : Even n)
    {h : ℝ} (hp : 0 < h) :
    let P := sechGridPrice G (n+2) h
    (n:ℝ)*jumpEntropy h n ≤ -2*log P + log 4 + 4*log ((n:ℝ)+2) ∧
    -2*log P ≤ (n:ℝ)*jumpEntropy h n + log 16 + log ((n:ℝ)+2) := by
  intro P
  obtain ⟨b,bl,bh,e⟩ := sech_grid_compare G n h ne hp
  have bp : 0 < b := by linarith
  have pp := grid_price_pos G n hp
  have lp : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by simp)
  have bu := log_le_log bp bh
  rw [log_mul (by norm_num) (by positivity),log_pow] at bu
  have E := congrArg Real.log e
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,log_mul bp.ne' (jump_det_pos n hp).ne'] at E
  push_cast at E bu
  have ls := log_le_log (by positivity : 0 < (n:ℝ)+1) (show (n:ℝ)+1 ≤ n+2 by linarith)
  unfold P jumpEntropy
  rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  constructor <;> linarith [log_nonneg bl,log_nonneg (by norm_num : (1:ℝ) ≤ 16)]

#print axioms grid_log_bounds
end KiwiLean.R033
