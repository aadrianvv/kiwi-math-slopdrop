module

public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic

@[expose] public section

open scoped ENNReal
open FormalMultilinearSeries
namespace KiwiLean.Wave5_6

noncomputable def binomialShift (a : ℕ → ℝ≥0∞) (u : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  ∑' l : ℕ, ∑' _ : {s : Finset (Fin (k+l)) // s.card=l}, a (k+l)*u^l

/-- Tonelli with nonnegative coefficients: binomial translation does not
require prior convergence and is valid even when either side is infinite. -/
theorem nonnegative_binomial_translation (a : ℕ → ℝ≥0∞) (u v : ℝ≥0∞) :
    (∑' k : ℕ, binomialShift a u k * v^k) = ∑' n : ℕ, a n*(u+v)^n := by
  calc
    _ = ∑' s : Σ k l : ℕ, {t : Finset (Fin (k+l)) // t.card=l},
        a (s.1+s.2.1)*u^s.2.1*v^s.1 := by
      rw [ENNReal.tsum_sigma']
      apply tsum_congr
      intro k
      rw [ENNReal.tsum_sigma']
      unfold binomialShift
      simp only [ENNReal.tsum_mul_right]
    _ = ∑' s : Σ n : ℕ, Finset (Fin n), a s.1*u^s.2.card*v^(s.1-s.2.card) := by
      rw [← changeOriginIndexEquiv.tsum_eq]
      apply tsum_congr
      rintro ⟨k,l,⟨s,hs⟩⟩
      change a (k+l)*u^l*v^k = a (k+l)*u^s.card*v^(k+l-s.card)
      rw [hs,Nat.add_sub_cancel]
    _ = _ := by
      rw [ENNReal.tsum_sigma']
      apply tsum_congr
      intro n
      rw [tsum_fintype]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum,Fin.sum_pow_mul_eq_add_pow]

/-- An upper bound for the shifted coefficients beyond the original
disc forces summability of the original radial sum at the translated
point. This is the nonnegative-series part of Pringsheim's theorem. -/
theorem original_finite_of_shift_majorant (a b : ℕ → ℝ≥0∞) (u v : ℝ≥0∞)
    (h : ∀ k, binomialShift a u k ≤ b k)
    (hB : (∑' k : ℕ, b k * v^k) < ∞) :
    (∑' n : ℕ, a n * (u+v)^n) < ∞ := by
  rw [← nonnegative_binomial_translation]
  exact lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun k => by gcongr; exact h k)) hB

#print axioms nonnegative_binomial_translation
end KiwiLean.Wave5_6
