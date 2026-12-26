import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Exact variational optimization over cluster masses, used in the
small-target capacity estimate. Arbitrary signed mass assignments are
allowed in the lower bound; the minimizer is a positive probability mass. -/
namespace KiwiLean.S0003
open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem capacitySplit (C s : ι → ℝ) (hC : ∀ i, 0 < C i)
    (hs : ∑ i, s i = 1) :
    1 / (∑ i, C i) ≤ ∑ i, (s i)^2 / C i := by
  classical
  let S : ℝ := ∑ i, C i
  have hS : 0 < S := Finset.sum_pos (fun i _ => hC i) Finset.univ_nonempty
  have hterm (i : ι) :
      (s i - C i / S)^2 / C i =
        (s i)^2 / C i - (2/S) * s i + C i / S^2 := by
    field_simp [(hC i).ne', hS.ne']
    ring
  have hnon : 0 ≤ ∑ i, (s i - C i / S)^2 / C i :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hC i).le
  simp_rw [hterm] at hnon
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_div, hs, mul_one] at hnon
  change 0 ≤ (∑ i, (s i)^2 / C i) - 2/S + S/S^2 at hnon
  have hratio : S / S^2 = 1/S := by field_simp
  rw [hratio, show 2/S = 2*(1/S) by ring] at hnon
  change 1/S ≤ ∑ i, (s i)^2 / C i
  linarith

theorem capacitySplit_attained (C : ι → ℝ) (hC : ∀ i, 0 < C i) :
    ∃ s : ι → ℝ, (∀ i, 0 < s i) ∧ (∑ i, s i = 1) ∧
      (∑ i, (s i)^2 / C i) = 1/(∑ i, C i) := by
  classical
  let S : ℝ := ∑ i, C i
  have hS : 0 < S := Finset.sum_pos (fun i _ => hC i) Finset.univ_nonempty
  refine ⟨fun i => C i / S, fun i => div_pos (hC i) hS, ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self hS.ne'
  · have hh (i : ι) : (C i / S)^2 / C i = C i / S^2 := by
      field_simp [(hC i).ne', hS.ne']
    simp_rw [hh]
    rw [← Finset.sum_div]
    change S/S^2 = 1/S
    field_simp

#print axioms capacitySplit
#print axioms capacitySplit_attained
end
end KiwiLean.S0003
