import RadixSpecialization
import Mathlib.FieldTheory.Minpoly.Field
namespace KiwiLean.P3a
open Polynomial

/-- A relative-degree obstruction for the grouped root-of-unity relations. -/
theorem aeval_zero_under_minpoly_degree {K L : Type*} [Field K] [Field L] [Algebra K L]
    (x : L) (_hx : IsIntegral K x) (P : K[X])
    (hdeg : P.natDegree < (minpoly K x).natDegree) (h : aeval x P=0) :
    P=0 := by
  by_contra hn
  exact (not_le_of_gt hdeg) (natDegree_le_of_dvd (minpoly.dvd K x h) hn)

theorem aeval_zero_missing_coefficient {K L : Type*} [Field K] [Field L] [Algebra K L]
    (x : L) (_hx : IsIntegral K x) (P : K[X])
    (hdeg : P.natDegree ≤ (minpoly K x).natDegree) (h : aeval x P=0)
    (j : ℕ) (hj : (minpoly K x).coeff j≠0) (hPj : P.coeff j=0) :
    P=0 := by
  by_contra hn
  obtain ⟨Q,hQ⟩ := minpoly.dvd K x h
  have hnQ : Q≠0 := by
    intro he
    exact hn (by rw [hQ,he,mul_zero])
  have hnM : minpoly K x≠0 := fun he => hn (by rw [hQ,he,zero_mul])
  have hdQ : Q.natDegree=0 := by
    have H := hdeg
    rw [hQ,natDegree_mul hnM hnQ] at H
    omega
  have H := eq_C_of_natDegree_eq_zero hdQ
  rw [hQ,H,coeff_mul_C] at hPj
  have H' := (mul_eq_zero.mp hPj).resolve_left hj
  exact hnQ (by rw [H,H',C_0])

#print axioms aeval_zero_under_minpoly_degree
#print axioms aeval_zero_missing_coefficient
end KiwiLean.P3a
