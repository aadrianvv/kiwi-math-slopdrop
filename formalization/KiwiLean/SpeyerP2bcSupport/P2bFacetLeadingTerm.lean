module

public import KiwiLean.SpeyerP2bcSupport.P2bFaceKTerm
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Polynomial
open scoped Classical BigOperators

variable {U R : Type*} [Fintype U] [DecidableEq U] [CommRing R]

theorem faceK_specializing_factor (v : U → R) (F : Finset U) :
    faceKTerm (fun i => (1 : R[X]) - X * C (v i)) F =
      (∏ i ∈ F, ((1 : R[X]) - X * C (v i))) *
      C (∏ i ∈ Finset.univ \ F, v i) * X^((Finset.univ \ F).card) := by
  unfold faceKTerm
  have H (i : U) : 1 - ((1 : R[X]) - X * C (v i)) = C (v i) * X := by
    rw [sub_sub_cancel, mul_comm]
  simp only [H,Finset.prod_mul_distrib,Finset.prod_const,map_prod]
  ring

theorem faceK_specializing_coeff (v : U → R) (F : Finset U) (d : ℕ)
    (hd : d≤(Finset.univ\F).card) :
    (faceKTerm (fun i => (1 : R[X])-X*C (v i)) F).coeff d =
      if d=(Finset.univ\F).card then ∏ i∈Finset.univ\F, v i else 0 := by
  rw [faceK_specializing_factor]
  by_cases h : d=(Finset.univ\F).card
  · rw [ite_eq_left h,h,coeff_mul_X_pow']
    rw [Nat.sub_self, mul_comm,coeff_C_mul]
    simp [coeff_zero_prod]
  · rw [ite_eq_right h,coeff_mul_X_pow']
    simp [show ¬(Finset.univ\F).card≤d from by omega]

/-- At the least possible degree, smaller faces contribute zero; a largest
face contributes the monomial of its complementary labels, with weight one. -/
theorem activityK_leading_coefficient (P : Finset U → Prop) [DecidablePred P]
    (v : U → R) (d : ℕ)
    (h : ∀ F, P F → d≤(Finset.univ\F).card) :
    (∑ F : Finset U, if P F then
       faceKTerm (fun i => (1 : R[X])-X*C (v i)) F else 0).coeff d =
      ∑ F : Finset U, if P F ∧ d=(Finset.univ\F).card then
        ∏ i∈Finset.univ\F, v i else 0 := by
  rw [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro F _
  by_cases hf : P F
  · simpa only [hf,ite_true,true_and] using faceK_specializing_coeff v F d (h F hf)
  · simp [hf]

#print axioms activityK_leading_coefficient
end KiwiLean.Speyer.Structure.Cells
