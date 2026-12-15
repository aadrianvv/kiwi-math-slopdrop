import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# R192 §1: finite-intensity Poisson count splitting

If the total count is Poisson and each of its points receives an
independent Bernoulli label, then the two resulting counts are
independent Poisson variables with the two split rates. We prove this
as an exact equality of measures, using Mathlib's actual binomial law
for the conditional count. It is not a construction of a sigma-finite
marked point process.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped unitInterval NNReal ENNReal Nat

namespace KiwiLean.R192.FinitePoissonSplit

/-- Conditional on total count n, the number of successes is binomial;
the second output counts failures. -/
noncomputable def conditionalSplit (n : ℕ) (p : I) : Measure (ℕ × ℕ) :=
  (binomial n p).map (fun k => (k, n - k))

/-- First sample the uncolored Poisson count, then split it by the labels. -/
noncomputable def splitCounts (r : ℝ≥0) (p : I) : Measure (ℕ × ℕ) :=
  Measure.sum (fun n => poissonMeasure r {n} • conditionalSplit n p)

def firstRate (r : ℝ≥0) (p : I) : ℝ≥0 :=
  ⟨(r : ℝ) * (p : ℝ), mul_nonneg r.2 p.2.1⟩

def secondRate (r : ℝ≥0) (p : I) : ℝ≥0 :=
  ⟨(r : ℝ) * (1 - (p : ℝ)), mul_nonneg r.2 (sub_nonneg.mpr p.2.2)⟩

private theorem conditionalSplit_singleton (p : I) (n k l : ℕ) :
    conditionalSplit n p {(k,l)} =
      if n = k + l then binomial n p {k} else 0 := by
  classical
  let f : ℕ → ℕ × ℕ := fun i => (i,n-i)
  change (binomial n p).map f {(k,l)} = _
  rw [Measure.map_apply .of_discrete (measurableSet_singleton _)]
  nth_rewrite 1 [binomial_eq_sum_dirac]
  rw [Measure.finsetSum_apply]
  have onlyPoint (i : ℕ) (hi : i ∈ Finset.Iic n) (h : i ∈ f ⁻¹' {(k,l)}) :
      i = k ∧ n = k + l := by
    have eq : (i, n - i) = (k, l) := h
    have left := congrArg Prod.fst eq
    have right := congrArg Prod.snd eq
    exact ⟨left, (Nat.add_sub_of_le (Finset.mem_Iic.mp hi)).symm.trans (congrArg₂ (· + ·) left right)⟩
  have noMass (i : ℕ) (h : i ∉ f ⁻¹' {(k,l)}) :
      (ENNReal.ofReal ((n.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (n - i)) •
        Measure.dirac i) (f ⁻¹' {(k,l)}) = 0 := by
    rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem h, smul_zero]
  by_cases same : n = k + l
  · rw [ite_eq_left same, Finset.sum_eq_single k]
    · have inFiber : k ∈ f ⁻¹' {(k,l)} := by
        change (k, n - k) ∈ ({(k,l)} : Set (ℕ × ℕ))
        simp [same]
      rw [Measure.smul_apply, Measure.dirac_apply_of_mem inFiber, smul_eq_mul, mul_one,
        binomial_singleton]
    · exact fun i hi ne => noMass i (fun h => ne (onlyPoint i hi h).1)
    · exact fun h => (h (Finset.mem_Iic.mpr (by rw [same]; exact Nat.le_add_right k l))).elim
  · rw [ite_eq_right same]
    exact Finset.sum_eq_zero (fun i hi => noMass i (fun h => same (onlyPoint i hi h).2))

theorem splitCounts_singleton (r : ℝ≥0) (p : I) (k l : ℕ) :
    splitCounts r p {(k,l)} = poissonMeasure r {k+l} * binomial (k+l) p {k} := by
  classical
  rw [splitCounts, Measure.sum_apply _ (measurableSet_singleton _)]
  simp only [Measure.smul_apply, smul_eq_mul, conditionalSplit_singleton]
  rw [tsum_eq_single (k+l)]
  · simp
  · exact fun n neq => by rw [ite_eq_right neq, mul_zero]

private theorem poisson_mul_binomial_real (r : ℝ≥0) (p : I) (k l : ℕ) :
    (poissonMeasure r).real {k+l} * (binomial (k+l) p).real {k} =
      (poissonMeasure (firstRate r p)).real {k} * (poissonMeasure (secondRate r p)).real {l} := by
  rw [poissonMeasure_real_singleton, binomial_real_singleton,
    poissonMeasure_real_singleton, poissonMeasure_real_singleton]
  change (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (k + l) / ((k+l).factorial : ℝ)) *
    (((k+l).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (k + l - k)) =
    (Real.exp (-((r : ℝ) * (p : ℝ))) * ((r : ℝ) * (p : ℝ)) ^ k / (k.factorial : ℝ)) *
      (Real.exp (-((r : ℝ) * (1 - (p : ℝ)))) * ((r : ℝ) * (1 - (p : ℝ))) ^ l / (l.factorial : ℝ))
  have fact : ((k+l).choose k : ℝ) * (k.factorial : ℝ) * (l.factorial : ℝ) = ((k+l).factorial : ℝ) := by
    exact_mod_cast (show (k+l).choose k * k.factorial * l.factorial = (k+l).factorial by
      simpa only [Nat.add_sub_cancel_left] using
        (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)))
  have ratio : ((k+l).choose k : ℝ) / ((k+l).factorial : ℝ) = (k.factorial : ℝ)⁻¹ * (l.factorial : ℝ)⁻¹ := by
    apply (div_eq_iff (by positivity : ((k+l).factorial : ℝ) ≠ 0)).mpr
    rw [← fact]
    field_simp
  have exponential : Real.exp (-(r : ℝ)) =
      Real.exp (-((r : ℝ) * (p : ℝ))) * Real.exp (-((r : ℝ) * (1 - (p : ℝ)))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Nat.add_sub_cancel_left, exponential, pow_add, mul_pow, mul_pow]
  calc
    _ = Real.exp (-((r : ℝ) * (p : ℝ))) * Real.exp (-((r : ℝ) * (1 - (p : ℝ)))) *
        ((r : ℝ)^k * (p : ℝ)^k * ((r : ℝ)^l * (1 - (p : ℝ))^l)) *
        (((k+l).choose k : ℝ) / ((k+l).factorial : ℝ)) := by ring
    _ = _ := by rw [ratio]; ring

/-- The entire law is a product measure, not just a pair of Poisson
marginal laws. The first and second rates sum to the uncolored rate. -/
theorem splitCounts_eq_independent_poisson (r : ℝ≥0) (p : I) :
    splitCounts r p = (poissonMeasure (firstRate r p)).prod (poissonMeasure (secondRate r p)) := by
  apply Measure.ext_of_singleton
  rintro ⟨k,l⟩
  rw [splitCounts_singleton, ← singleton_prod_singleton, Measure.prod_prod]
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (measure_lt_top _ _).ne (measure_lt_top _ _).ne)
    (ENNReal.mul_ne_top (measure_lt_top _ _).ne (measure_lt_top _ _).ne)).mp
  simpa only [ENNReal.toReal_mul, ← measureReal_def] using poisson_mul_binomial_real r p k l

/-- The real probability-generating function, including arguments
outside the unit interval. The exponential series supplies the sum. -/
theorem integral_power_poisson (r : ℝ≥0) (z : ℝ) :
    ∫ n : ℕ, z ^ n ∂(poissonMeasure r) = Real.exp ((r : ℝ) * (z - 1)) := by
  rw [integral_poissonMeasure]
  calc
    ∑' n : ℕ, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) • z ^ n
        = ∑' n : ℕ, Real.exp (-(r : ℝ)) * (((r : ℝ) * z) ^ n / (n.factorial : ℝ)) := by
          congr with n
          rw [smul_eq_mul, mul_pow]
          ring
    _ = Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * z) := by
      rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * z)).tsum_eq, ← Real.exp_eq_exp_ℝ]
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

end KiwiLean.R192.FinitePoissonSplit
