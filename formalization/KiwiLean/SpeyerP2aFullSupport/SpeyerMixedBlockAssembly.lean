module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedBasisLocal
public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedFiberIntervals

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set Matroid Polynomial
open scoped BigOperators Classical Polynomial

theorem weighted_product_min_coeff {I : Type*} [Fintype I] (p : I → ℝ[X]) (k : I → ℕ)
    (h : ∀ i, ∃ q : ℝ[X], 0 ≤ q.coeff 0 ∧ p i = X^(k i)*q) :
    ∀ d ≤ ∑ i, k i, 0 ≤ (∏ i, p i).coeff d := by
  choose q hq hpeq using h
  have E : (∏ i, p i) = X^(∑ i, k i) * ∏ i, q i := by
    simp only [hpeq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  intro d hd
  rw [E,mul_comm,coeff_mul_X_pow']
  split
  · next H =>
    have K : d-∑ i, k i=0 := by omega
    rw [K,coeff_zero_eq_eval_zero]
    change 0 ≤ evalRingHom (0:ℝ) (∏ i, q i)
    rw [map_prod]
    exact Finset.prod_nonneg (fun i _ => by simpa only [coe_evalRingHom,←coeff_zero_eq_eval_zero] using hq i)
  · exact le_rfl

theorem scalar_times_trailing_nonnegative {I J : Type*} [Fintype I] [Fintype J]
    (q : I → ℝ) (p : J → ℝ[X]) (a l : I → ℕ) (k : J → ℕ) (d : ℕ)
    (hdeg : (∑ i, a i)+d = (∑ i, l i)+∑ j, k j)
    (hq : ∀ i, q i≠0 → l i ≤ a i)
    (hsharp : ∀ i, a i=l i → 0 ≤ q i)
    (hp : ∀ j, ∃ r : ℝ[X], 0 ≤ r.coeff 0 ∧ p j=X^(k j)*r) :
    0 ≤ (∏ i, q i)*(∏ j, p j).coeff d := by
  by_cases hn : ∀ i, q i≠0
  · have H : ∑ i, l i ≤ ∑ i, a i := Finset.sum_le_sum (fun i _ => hq i (hn i))
    have hd : d ≤ ∑ j, k j := by omega
    by_cases hlt : d < ∑ j,k j
    · choose r hpr hpr' using hp
      have E : (∏ j, p j) = X^(∑ j, k j) * ∏ j, r j := by
        simp only [hpr', Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [E,mul_comm (X^_) _,coeff_mul_X_pow',ite_eq_right (not_le_of_gt hlt),mul_zero]
    · have hEQ : ∑ i, a i = ∑ i, l i := by omega
      have he := (Finset.sum_eq_sum_iff_of_le (fun i _ => hq i (hn i))).mp hEQ.symm
      exact mul_nonneg (Finset.prod_nonneg fun i _ => hsharp i (he i (Finset.mem_univ _)).symm)
        (weighted_product_min_coeff p k hp d hd)
  · obtain ⟨i,hi⟩ := not_forall.mp hn
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (not_not.mp hi),zero_mul]

#print axioms scalar_times_trailing_nonnegative
end KiwiLean.Speyer.Structure.Cells
