import RationalProduct
import Mathlib.Algebra.Polynomial.Degree.Operations

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical

theorem truncNumerator_degree_le (P : ℤ⟦X⟧) (N : ℕ) :
    (truncNumerator P N).natDegree ≤ N := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  unfold truncNumerator
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro k hk
  have H := Finset.mem_range.mp hk
  simp [Polynomial.coeff_monomial,show k ≠ n by omega]

/-- The least coefficient onset equals the degree of the actual numerator;
the constant from there onward is its value at one. -/
theorem numerator_degree_iff_onset (P : ℤ⟦X⟧) (Q : ℤ[X]) (N : ℕ)
    (h : (1-PowerSeries.X)*P = (Q:ℤ⟦X⟧)) :
    Q.natDegree ≤ N ↔ ∀ n ≥ N, PowerSeries.coeff n P = Q.eval 1 := by
  constructor
  · intro hn
    have H (j : ℕ) : PowerSeries.coeff (N+j) P = PowerSeries.coeff N P := by
      induction j with
      | zero => simp
      | succ j ih =>
        have he := congrArg (PowerSeries.coeff (N+j+1)) h
        rw [numerator_coeff_succ,Polynomial.coeff_coe,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at he
        exact (sub_eq_zero.mp he).trans ih
    have hQ : truncNumerator P N = Q := by
      apply Polynomial.coe_injective
      rw [←h]
      have hC (n : ℕ) (hn' : n ≥ N) : coeff n P = coeff N P := by
        simpa only [Nat.add_sub_of_le hn'] using H (n-N)
      exact (numerator_eq_of_eventual_coeff P N _ hC).1.symm
    rw [←hQ,numerator_eval_one]
    intro n hN
    simpa only [Nat.add_sub_of_le hN] using H (n-N)
  · intro hc
    have H : truncNumerator P N = Q :=
      Polynomial.coe_injective ℤ ((numerator_eq_of_eventual_coeff P N _ hc).1.symm.trans h)
    rw [←H]
    exact truncNumerator_degree_le P N

#print axioms numerator_degree_iff_onset
end KiwiLean.P3a
