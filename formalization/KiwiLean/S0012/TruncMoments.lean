import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Truncation estimates needed for the nondeterministic population limit.
Only E[N(log(1+N))²] is used, so these estimates apply to the real witness
which has *no* finite (1+ε)-moment. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

def lowOffspring (K : ℝ) (k : ℕ) : ℝ := if (k:ℝ)≤K then k else 0
def highOffspring (K : ℝ) (k : ℕ) : ℝ := (k:ℝ)-lowOffspring K k

theorem low_bounds (K : ℝ) (hK : 0 ≤ K) (k : ℕ) : 0 ≤ lowOffspring K k ∧ lowOffspring K k ≤ K ∧ lowOffspring K k ≤ k := by
  by_cases h : (k:ℝ) ≤ K <;> simp [lowOffspring,h,hK]

theorem high_bounds (K : ℝ) (hK : 0 ≤ K) (k : ℕ) : 0 ≤ highOffspring K k ∧ highOffspring K k≤k := by
  have h:=low_bounds K hK k; unfold highOffspring; exact ⟨sub_nonneg.mpr h.2.2,sub_le_self _ h.1⟩

theorem high_log_square_bound {K : ℝ} (hK : 1<K) (k : ℕ) :
    highOffspring K k * (Real.log K)^2 ≤ (k:ℝ)*(Real.log (1+(k:ℝ)))^2 := by
  by_cases h : (k:ℝ) ≤ K
  · simp [highOffspring,lowOffspring,h]; positivity
  · have hk : K<(k:ℝ) := lt_of_not_ge h
    have hl := Real.log_le_log (by linarith : 0<K) (by linarith : K ≤ 1+(k:ℝ))
    have hp := Real.log_pos hK
    simp only [highOffspring,lowOffspring,h,ite_false,sub_zero]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hl) (Nat.cast_nonneg _)

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem low_memLp {K : ℝ} (hK : 0≤K) : MemLp (lowOffspring K) 2 ν :=
  MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable K
    (ae_of_all _ fun k => by simpa [Real.norm_eq_abs,abs_of_nonneg (low_bounds K hK k).1] using (low_bounds K hK k).2.1)

theorem variance_low_le {K : ℝ} (hK : 0≤K) (hI : Integrable (fun k : ℕ => (k:ℝ)) ν) :
    variance (lowOffspring K) ν ≤ K * ∫ k, (k:ℝ) ∂ν := by
  apply (variance_le_expectation_sq (low_memLp ν hK).aestronglyMeasurable).trans
  rw [← integral_const_mul]
  apply integral_mono (low_memLp ν hK).integrable_sq (hI.const_mul _)
  intro k; have hl := low_bounds K hK k
  calc
    lowOffspring K k ^ 2 = lowOffspring K k * lowOffspring K k := sq _
    _ ≤ K*(k:ℝ) := mul_le_mul hl.2.1 hl.2.2 hl.1 hK

theorem high_integrable {K : ℝ} (hK : 0≤K) (hI : Integrable (fun k : ℕ => (k:ℝ)) ν) : Integrable (highOffspring K) ν :=
  hI.sub ((low_memLp ν hK).integrable (by norm_num))

theorem high_tail_bound {K : ℝ} (hK : 1<K) (hI : Integrable (fun k : ℕ => (k:ℝ)) ν)
    (hlog : Integrable (fun k : ℕ => (k:ℝ)*(Real.log (1+(k:ℝ)))^2) ν) :
    (∫ k, highOffspring K k ∂ν) * (Real.log K)^2 ≤ ∫ k, (k:ℝ)*(Real.log (1+(k:ℝ)))^2 ∂ν := by
  rw [← integral_mul_const]
  exact integral_mono ((high_integrable ν (by linarith) hI).mul_const _) hlog (high_log_square_bound hK)

theorem mixed_increment_summable {r C D : ℝ} (hr : 0 ≤ r) (hr' : r<1) :
    Summable (fun n : ℕ => C*r^n + D*(1/(n:ℝ)^2)) :=
  ((summable_geometric_of_lt_one hr hr').mul_left C).add (((Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ))).mul_left D))

#print axioms high_tail_bound
#print axioms variance_low_le
end
end KiwiLean.S0012
