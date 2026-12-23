import KiwiLean.S0012.Generation
import KiwiLean.S0012.Branching
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! True first moment of every legal GW generation, using the root and
entire iid forest distribution on the literal Ulam product probability. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

def offspringMean : ℝ≥0∞ := ∫⁻ k : ℕ, (k:ℝ≥0∞) ∂ν

private theorem gen_measENN (n : ℕ) : Measurable (fun T : Tree => (generation T n:ℝ≥0∞)) :=
  (measurable_of_countable (fun k : ℕ => (k:ℝ≥0∞))).comp (measurable_generation n)

theorem generation_expected_rec (n : ℕ) :
    ∫⁻ T, (generation T (n+1):ℝ≥0∞) ∂gw ν =
      offspringMean ν * ∫⁻ T, (generation T n:ℝ≥0∞) ∂gw ν := by
  let F (k : ℕ) (X : ℕ → Tree) : ℝ≥0∞ := ∑ i ∈ Finset.range k, (generation (X i) n:ℝ≥0∞)
  have hm (k : ℕ) : Measurable (F k) := by
    unfold F
    exact Finset.measurable_sum _ fun i _ => (gen_measENN n).comp (measurable_pi_apply i)
  have e (T : Tree) : (generation T (n+1):ℝ≥0∞) = F (T []) (forest [] T) := by
    rw [generation_succ,Nat.cast_sum]
    simp [F,forest]
  simp_rw [e,offspring_and_forest ν F hm]
  let G := ∫⁻ T, (generation T n:ℝ≥0∞) ∂gw ν
  have forestInt (k : ℕ) : ∫⁻ X, F k X ∂Measure.infinitePi (fun _ : ℕ => gw ν) = (k:ℝ≥0∞)*G := by
    unfold F
    rw [lintegral_finsetSum (f:=fun i (X : ℕ→Tree) => (generation (X i) n:ℝ≥0∞)) _ (fun i _ => (gen_measENN n).comp (measurable_pi_apply i))]
    have he (i : ℕ) : ∫⁻ X : ℕ → Tree, (generation (X i) n:ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => gw ν) = G :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => gw ν) i).lintegral_comp (gen_measENN n)
    simp [he]
  simp_rw [forestInt,← mul_assoc]
  rw [ENNReal.tsum_mul_right]
  congr 1
  rw [offspringMean,lintegral_countable']
  congr 1; funext k; rw [mul_comm]

/-- The expected size of the true level `n` is exactly the mean to the
power n (including the infinite-mean case in extended nonnegative reals). -/
theorem generation_expected (n : ℕ) :
    ∫⁻ T, (generation T n:ℝ≥0∞) ∂gw ν = (offspringMean ν)^n := by
  induction n with
  | zero => simp [generation_zero]
  | succ n ih => rw [generation_expected_rec,ih,pow_succ',mul_comm]

#print axioms generation_expected_rec
#print axioms generation_expected
end
end KiwiLean.S0012
