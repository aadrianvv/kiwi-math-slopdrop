import KiwiLean.WeightEnumerator.Wave41_8Radix
import Mathlib.Algebra.Polynomial.BigOperators

namespace KiwiLean.Wave41_8
open scoped BigOperators Classical
noncomputable section

variable {I I' : Type*} [Fintype I] [Fintype I']

def codePolynomial (C : Submodule Bit (Mask I)) : Polynomial ℕ := by
  classical
  exact ∑ c : C, Polynomial.X^(weight c.val)

theorem codePolynomial_degree (C : Submodule Bit (Mask I)) :
    (codePolynomial C).natDegree≤Fintype.card I := by
  classical
  unfold codePolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro c _
  exact (Polynomial.natDegree_X_pow_le _).trans (weight_le_dimension _)

theorem codePolynomial_digits (C : Submodule Bit (Mask I)) (k : ℕ) :
    (codePolynomial C).coeff k≤2^Fintype.card I := by
  classical
  have HC := Fintype.card_le_of_injective (fun c : C => c.val) Subtype.val_injective
  rw [Fintype.card_fun,ZMod.card] at HC
  unfold codePolynomial
  rw [Polynomial.finsetSum_coeff]
  refine le_trans ?_ HC
  calc
    _ ≤ ∑ c : C,(1:ℕ) := Finset.sum_le_sum (fun c _ => by rw [Polynomial.coeff_X_pow]; split <;> omega)
    _ = _ := by simp

theorem codePolynomial_equal_by_eval (C : Submodule Bit (Mask I)) (D : Submodule Bit (Mask I')) (n : ℕ)
    (hC : Fintype.card I≤n) (hD : Fintype.card I'≤n) :
    (codePolynomial C).eval (2^(n+1))=(codePolynomial D).eval (2^(n+1)) ↔
      codePolynomial C=codePolynomial D := by
  have hB : 1<(2:ℕ)^(n+1) := one_lt_pow₀ (by norm_num) (by omega)
  apply poly_eval_inj_of_digits (n:=n+1) hB
  · have H := codePolynomial_degree C
    omega
  · have H := codePolynomial_degree D
    omega
  · intro j _
    exact (codePolynomial_digits C j).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  · intro j _
    exact (codePolynomial_digits D j).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))

theorem codePolynomial_eval_count {M : Type*} [Fintype M] (C : Submodule Bit (Mask I))
    (basisEncode : M ≃ C) (t : ℕ) :
    (codePolynomial C).eval (2^t)=Nat.card (CountingWitnesses (fun m => (basisEncode m).val) t) := by
  classical
  rw [accepted_witness_count]
  unfold codePolynomial
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_pow,Polynomial.eval_X]
  exact (Fintype.sum_equiv basisEncode (fun m => (2^t)^weight (basisEncode m).val) _ (fun m => rfl)).symm

#print axioms codePolynomial_equal_by_eval
#print axioms codePolynomial_eval_count
end
end KiwiLean.Wave41_8
