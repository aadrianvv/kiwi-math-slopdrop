import KiwiLean.R033.JumpReturnSeries
import KiwiLean.R033.JumpLogRate
import KiwiLean.R033.JumpTraceLimit
import KiwiLean.R033.JumpLogTrace

/-! The finite walk determinant is bounded below by the symbol integral and its normalized logarithm converges to that integral at every fixed sufficiently small mesh. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem jumpRate_limit : Tendsto jumpRate (𝓝[>] 0) (𝓝 (3/16)) := jump_log_rate

def jumpEntropy (h : ℝ) (n : ℕ) := -log (1 - jumpMatrix n h).det / n

theorem jumpEntropy_sum {h : ℝ} (hp : 0 < h) (n : ℕ) :
    HasSum (fun m : ℕ => normalizedTrace h (m+1) n / (m+1)) (jumpEntropy h n) := by
  refine ((jump_log_trace n hp).div_const n).congr_fun ?_
  intro m
  unfold normalizedTrace
  ring

theorem jumpEntropy_bound {h : ℝ} (hp : 0 < h) (hh : h ≤ 1/2) (n : ℕ) :
    jumpEntropy h n ≤ 2*h*jumpRate h := by
  refine hasSum_le (fun m => ?_) (jumpEntropy_sum hp n) (jump_return_series hp hh)
  exact div_le_div_of_nonneg_right (normalizedTrace_range hp _ _).2 (by positivity)

theorem jumpEntropy_limit {h : ℝ} (hp : 0 < h) (hh : h ≤ 1/2) :
    Tendsto (jumpEntropy h) atTop (𝓝 (2*h*jumpRate h)) := by
  let f := fun n m : ℕ => normalizedTrace h (m+1) n / (m+1)
  let g := fun m : ℕ => jumpCoeff h (m+1) 0 / (m+1)
  have lim (m) : Tendsto (fun n => f n m) atTop (𝓝 (g m)) :=
    (normalizedTrace_limit hp _).div_const _
  have bd (n m : ℕ) : ‖f n m‖ ≤ g m := by
    obtain ⟨le,hi⟩ := normalizedTrace_range hp (m+1) n
    unfold f g
    rw [Real.norm_of_nonneg (div_nonneg le (by positivity))]
    exact div_le_div_of_nonneg_right hi (by positivity)
  have T := tendsto_tsum_of_dominated_convergence (jump_return_series hp hh).summable lim
    (Eventually.of_forall bd)
  rw [show ∑' m, g m = 2*h*jumpRate h from (jump_return_series hp hh).tsum_eq] at T
  exact T.congr (fun n => (jumpEntropy_sum hp n).tsum_eq)

#print axioms jumpEntropy_limit
#print axioms jumpEntropy_bound
end KiwiLean.R033
