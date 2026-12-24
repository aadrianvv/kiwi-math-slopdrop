module

public import KiwiLean.R191.PoissonLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# R191: lower transfer from the binomial to the Poisson model

Conditioning on the count cannot increase the average conditional variance.
On the central interval [r/2,2r] we use the binomial lower bound. Rather
than summing an indicator, we minorize it by a quadratic polynomial whose
Poisson expectation is exactly 1−4/r.
-/

@[expose] public section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

noncomputable section

namespace KiwiLean.R191

theorem poissonWeight_first (r : ℝ≥0) :
    HasSum (fun n => poissonWeight r n * (n:ℝ)) (r:ℝ) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Nat.cast_zero,mul_zero,sum_range_one,sub_zero,Nat.cast_succ,poissonWeight_succ]
  simpa only [mul_one] using (poissonWeight_mass r).mul_left (r:ℝ)

theorem poissonWeight_second (r : ℝ≥0) :
    HasSum (fun n => poissonWeight r n * (n:ℝ)^2) ((r:ℝ)^2 + (r:ℝ)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sum_range_one,sub_zero,
    Nat.cast_succ]
  have h := ((poissonWeight_first r).add (poissonWeight_mass r)).mul_left (r:ℝ)
  rw [show (r:ℝ) * ((r:ℝ)+1) = (r:ℝ)^2 + (r:ℝ) by ring] at h
  refine h.congr_fun fun n => ?_
  rw [sq,← mul_assoc,poissonWeight_succ]
  ring

theorem poissonWeight_centered (r : ℝ≥0) :
    HasSum (fun n => poissonWeight r n * ((n:ℝ) - r)^2) (r:ℝ) := by
  have h := ((poissonWeight_second r).sub ((poissonWeight_first r).mul_right (2*(r:ℝ)))).add
    ((poissonWeight_mass r).mul_right ((r:ℝ)^2))
  rw [show (r:ℝ)^2 + r - r * (2*(r:ℝ)) + 1 * (r:ℝ)^2 = r by ring] at h
  exact h.congr_fun fun n => by ring

/-- A Chebyshev minorant summing to at least 1/2 for r≥8. -/
private theorem poisson_quadratic {r : ℝ≥0} (hr : 0 < (r:ℝ)) :
    HasSum (fun n => poissonWeight r n * (1 - 4 * ((n:ℝ)-r)^2 / (r:ℝ)^2))
      (1 - 4/(r:ℝ)) := by
  have h := (poissonWeight_mass r).sub ((poissonWeight_centered r).mul_right (4/(r:ℝ)^2))
  rw [show (r:ℝ) * (4/(r:ℝ)^2) = 4/(r:ℝ) by field_simp] at h
  exact h.congr_fun fun n => by ring

private theorem poisson_minorant_nonpos {r : ℝ≥0} (hr : 0 < (r:ℝ)) {n : ℕ}
    (hn : ¬ ((r:ℝ)/2 ≤ n ∧ (n:ℝ) ≤ 2*r)) :
    1 - 4 * ((n:ℝ)-r)^2 / (r:ℝ)^2 ≤ 0 := by
  rw [sub_nonpos,le_div_iff₀ (by positivity)]
  rcases not_and_or.mp hn with h | h
  · have hs : (r:ℝ)^2 ≤ (2*((r:ℝ)-n))^2 :=
      pow_le_pow_left₀ hr.le (by linarith) _
    linarith
  · have hs : (r:ℝ)^2 ≤ (2*((n:ℝ)-r))^2 :=
      pow_le_pow_left₀ hr.le (by linarith) _
    linarith

/-- Uniform lower bound on the central range of fixed-size variances
implies a lower bound for the actual Poisson mixture law. -/
theorem poisson_variance_lower {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {F : Set α → ℝ} {r : ℝ≥0} {B : ℝ}
    (hr : 8 ≤ (r:ℝ)) (hF : ∀ i, Regular F i) (hbound : SampleEnvelope F)
    (hB : 0 ≤ B)
    (hcentral : ∀ n : ℕ, (r:ℝ)/2 ≤ n → (n:ℝ) ≤ 2*r →
      B ≤ variance (sample F n) (iid μ n)) :
    B/2 ≤ variance id (poissonLaw μ F r) := by
  let : IsProbabilityMeasure (poissonLaw μ F r) := poissonLaw_probability μ r hF
  let m := ∫ x, id x ∂poissonLaw μ F r
  have hr₀ : 0 < (r:ℝ) := by linarith
  have hp := poissonLaw_memLp μ r hF hbound
  have hsum := poissonLaw_hasSum μ r hF (f := fun x => (x-m)^2) (by fun_prop)
    (hp.sub (memLp_const m)).integrable_sq
  rw [variance_eq_integral measurable_id.aemeasurable]
  have hhalf : (1:ℝ)/2 ≤ 1 - 4/(r:ℝ) := by
    have := (div_le_iff₀ hr₀).mpr (show (4:ℝ) ≤ 1/2*r by linarith)
    linarith
  refine le_trans (show B/2 ≤ (1-4/(r:ℝ))*B from by
    simpa only [one_div,inv_mul_eq_div] using mul_le_mul_of_nonneg_right hhalf hB)
    (hasSum_le ?_ ((poisson_quadratic hr₀).mul_right B) hsum)
  intro n
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (poissonWeight_nonneg _ _)
  have hc : (1 - 4 * ((n:ℝ)-r)^2/(r:ℝ)^2)*B ≤ variance (sample F n) (iid μ n) := by
    by_cases hn : (r:ℝ)/2 ≤ n ∧ (n:ℝ) ≤ 2*r
    · exact (mul_le_of_le_one_left hB (sub_le_self _ (by positivity))).trans
        (hcentral n hn.1 hn.2)
    · exact (mul_nonpos_of_nonpos_of_nonneg (poisson_minorant_nonpos hr₀ hn) hB).trans
        (variance_nonneg _ _)
  rw [← variance_sub_const (hF n).meas.aestronglyMeasurable m] at hc
  exact hc.trans (variance_le_expectation_sq ((hF n).meas.sub measurable_const).aestronglyMeasurable)

end KiwiLean.R191
