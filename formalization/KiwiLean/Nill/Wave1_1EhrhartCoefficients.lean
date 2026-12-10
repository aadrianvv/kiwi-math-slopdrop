import KiwiLean.Nill.Wave1_1EulerianSeries
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped PowerSeries Polynomial BigOperators
namespace KiwiLean.Wave1_1

noncomputable def ehrhartNumeratorSeries (d : ℕ) (L : ℕ → ℝ) : ℝ⟦X⟧ :=
  (1-PowerSeries.X)^(d+1) * PowerSeries.mk L

/-- Error transfer from the finitely many lattice counts to the corresponding
ordinary Ehrhart numerator coefficients, with the exact Eulerian comparator. -/
theorem ehrhart_coefficients_close
    (d k : ℕ) (L : ℕ → ℝ) (V ε : ℝ)
    (herr : ∀ j ≤ k, |L j / V - (j : ℝ)^d| ≤ ε) :
    |PowerSeries.coeff k (ehrhartNumeratorSeries d L) / V -
        (shiftedEulerian d).coeff k| ≤
      ε * ∑ ij ∈ Finset.antidiagonal k,
        |PowerSeries.coeff ij.1 ((1-PowerSeries.X : ℝ⟦X⟧)^(d+1))| := by
  let H : ℝ⟦X⟧ := (1-PowerSeries.X)^(d+1)
  have hEuler : (shiftedEulerian d).coeff k =
      ∑ ij ∈ Finset.antidiagonal k, PowerSeries.coeff ij.1 H * (ij.2 : ℝ)^d := by
    rw [← Polynomial.coeff_coe, eulerian_times_series, PowerSeries.coeff_mul]
    simp only [powerValues, PowerSeries.coeff_mk, H]
  rw [hEuler, ehrhartNumeratorSeries, PowerSeries.coeff_mul, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  simp only [PowerSeries.coeff_mk]
  calc
    _ = |∑ ij ∈ Finset.antidiagonal k, PowerSeries.coeff ij.1 H *
        (L ij.2 / V - (ij.2 : ℝ)^d)| := by
          congr 1
          apply Finset.sum_congr rfl
          intro ij _
          rw [mul_sub, mul_div_assoc]
    _ ≤ ∑ ij ∈ Finset.antidiagonal k,
        |PowerSeries.coeff ij.1 H * (L ij.2 / V - (ij.2 : ℝ)^d)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ij ∈ Finset.antidiagonal k, ε * |PowerSeries.coeff ij.1 H| := by
      apply Finset.sum_le_sum
      intro ij hij
      rw [abs_mul, mul_comm ε]
      exact mul_le_mul_of_nonneg_left (herr _ (by
        have h := Finset.mem_antidiagonal.mp hij
        omega)) (abs_nonneg _)
    _ = _ := (Finset.mul_sum ..).symm

#print axioms ehrhart_coefficients_close
end KiwiLean.Wave1_1


