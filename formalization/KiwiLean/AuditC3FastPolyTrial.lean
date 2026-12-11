import KiwiLean.AuditC3Replay
import Mathlib.Algebra.Polynomial.Reverse

namespace KiwiLean.AuditC3
open Finset Polynomial
open scoped Polynomial

private theorem geom_coeff (e i : ℕ) :
    (geometricPolynomial e).coeff i = if i < e then 1 else 0 := by
  simp [geometricPolynomial, finsetSum_coeff, coeff_X_pow]

private theorem geom_degree {e : ℕ} (he : 0 < e) :
    (geometricPolynomial e).natDegree = e-1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [geom_coeff, ite_eq_right (by omega)]
  · rw [geom_coeff, ite_eq_left (by omega)]
    decide

theorem geom_reverse (e : ℕ) : (geometricPolynomial e).reverse = geometricPolynomial e := by
  by_cases he : 0 < e
  · ext i
    rw [coeff_reverse, geom_degree he, geom_coeff, geom_coeff]
    by_cases hi : i < e
    · have h : i ≤ e-1 := by omega
      rw [revAt_le h, ite_eq_left (by omega), ite_eq_left hi]
    · have h : e-1 < i := by omega
      rw [revAt_eq_self_of_lt h]
  · have h0 : e = 0 := by omega
    subst e
    simp [geometricPolynomial, reverse_zero]

theorem reference_reverse (es : List ℕ) :
    (es.map geometricPolynomial).prod.reverse = (es.map geometricPolynomial).prod := by
  induction es with
  | nil => simp [Polynomial.reverse, reflect_one]
  | cons e es ih =>
    simp only [List.map_cons, List.prod_cons, reverse_mul_of_domain, geom_reverse, ih]

theorem reference_coeff_symmetric (es : List ℕ) (i : ℕ)
    (hi : i ≤ (es.map geometricPolynomial).prod.natDegree) :
    let P := (es.map geometricPolynomial).prod
    P.coeff (P.natDegree-i) = P.coeff i := by
  let P := (es.map geometricPolynomial).prod
  have hh := congrArg (fun Q : ℕ[X] => Q.coeff i) (reference_reverse es)
  change P.reverse.coeff i = P.coeff i at hh
  rwa [coeff_reverse, revAt_le hi] at hh

#print axioms reference_coeff_symmetric

theorem geom_eval_fast {B e : ℕ} (hB : 1 < B) :
    (geometricPolynomial e).eval B = (B^e-1)/(B-1) := by
  apply Nat.eq_div_of_mul_eq_right (by omega)
  simp only [geometricPolynomial, eval_finsetSum, eval_pow, eval_X]
  rw [Nat.mul_comm]
  exact geom_sum_mul_of_one_le hB.le e

theorem packed_ref_eval {B : ℕ} (hB : 1 < B) (es : List ℕ) :
    (es.map geometricPolynomial).prod.eval B =
      (es.map (fun e => (B^e-1)/(B-1))).prod := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.prod_cons, eval_mul, geom_eval_fast hB, ih]

theorem reference_degree (es : List ℕ) (he : ∀ e ∈ es, 0 < e) :
    (es.map geometricPolynomial).prod.natDegree = (es.map (·-1)).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have h : 0 < e := he _ (by simp)
    have hne : geometricPolynomial e ≠ 0 := by
      intro hz
      have hh := geom_coeff e 0
      rw [hz, coeff_zero, ite_eq_left h] at hh
      omega
    have hne' : (es.map geometricPolynomial).prod ≠ 0 :=
      List.prod_ne_zero (by
        intro hq
        obtain ⟨k,hk,hz⟩ := List.mem_map.mp hq
        have hpos := he k (by simp [hk])
        have hh := geom_coeff k 0
        rw [hz, coeff_zero, ite_eq_left hpos] at hh
        omega)
    rw [List.map_cons, List.prod_cons, natDegree_mul hne hne', geom_degree h,
      ih (fun x hx => he x (by simp [hx])), List.map_cons, List.sum_cons]

theorem pack_reference_reverse (B : ℕ) (es : List ℕ) :
    let P := (es.map geometricPolynomial).prod
    packCoeffs B (P.natDegree+1) (fun i => P.coeff (P.natDegree+1-1-i)) = P.eval B := by
  intro P
  rw [eval_eq_sum_range, packCoeffs]
  apply sum_congr rfl
  intro i hi
  simp only [Nat.add_sub_cancel]
  have hidx : i ≤ P.natDegree := by have h := mem_range.mp hi; omega
  exact congrArg (fun x => x*B^i) (reference_coeff_symmetric es i hidx)

#print axioms pack_reference_reverse
#print axioms reference_degree
end KiwiLean.AuditC3
