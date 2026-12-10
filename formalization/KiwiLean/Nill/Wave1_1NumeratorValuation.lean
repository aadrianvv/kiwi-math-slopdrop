import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

open Polynomial
open scoped Polynomial PowerSeries BigOperators
namespace KiwiLean.Wave1_1

/-- Degree bounds survive any finite signed inclusion-exclusion sum of
lattice counting series of polytopes of dimensions at most d. -/
theorem numerator_degree_finite_sum
    {F : Type*} (faces : Finset F) (d : ℕ) (dim : F → ℕ) (c : F → ℝ)
    (L : F → ℝ⟦X⟧) (N : F → ℝ[X])
    (hdim : ∀ i ∈ faces, dim i ≤ d)
    (hdeg : ∀ i ∈ faces, (N i).natDegree ≤ dim i)
    (hN : ∀ i ∈ faces, (N i : ℝ⟦X⟧) = L i * (1-PowerSeries.X)^(dim i+1)) :
    ∃ P : ℝ[X], P.natDegree ≤ d ∧
      (P : ℝ⟦X⟧) = (∑ i ∈ faces, PowerSeries.C (c i) * L i) *
        (1-PowerSeries.X)^(d+1) := by
  let D (i : F) := Polynomial.C (c i) * N i * (1-Polynomial.X)^(d-dim i)
  refine ⟨∑ i ∈ faces, D i, ?_, ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    apply coeff_eq_zero_of_natDegree_lt
    suffices (D i).natDegree ≤ d by omega
    unfold D
    apply (natDegree_mul_le ..).trans
    have h₁ := natDegree_mul_le (p := Polynomial.C (c i)) (q := N i)
    have h₂ : ((1-Polynomial.X : ℝ[X])^(d-dim i)).natDegree ≤
        (d-dim i) * (1-Polynomial.X : ℝ[X]).natDegree := natDegree_pow_le
    have h₃ : (1-Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le ..).trans (by simp)
    have he : (N i).natDegree ≤ dim i := hdeg i hi
    have hd := hdim i hi
    simp only [natDegree_C, zero_add] at h₁
    have H := Nat.mul_le_mul_left (d-dim i) h₃
    simp only [mul_one] at H
    omega
  · change Polynomial.coeToPowerSeries.ringHom (∑ i ∈ faces, D i) = _
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [D, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
    rw [hN i hi]
    rw [mul_assoc, mul_assoc, ← pow_add, show dim i+1+(d-dim i) = d+1 by have := hdim i hi; omega]
    exact (mul_assoc ..).symm

#print axioms numerator_degree_finite_sum
end KiwiLean.Wave1_1

