module

public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Polynomial
open scoped BigOperators Polynomial Classical
variable {I R : Type*} [CommRing R]

theorem prod_one_CX_coeff (A : Finset I) (a : I → R) (k : ℕ) :
    (∏ i∈A, (1+C (a i)*X)).coeff k = ∑ S ∈ A.powersetCard k, ∏ i∈S, a i := by
  rw [Finset.prod_one_add, finsetSum_coeff, Finset.powersetCard_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.prod_mul_distrib,Finset.prod_const,← map_prod,coeff_C_mul_X_pow]
  by_cases H : S.card=k
  · simp [H]
  · have H' : k≠S.card := fun h => H h.symm
    simp [H,H']

theorem prod_one_CX_coeff_one (A : Finset I) (a : I → R) :
    (∏ i∈A, (1+C (a i)*X)).coeff 1 = ∑ i∈A, a i := by
  classical
  rw [prod_one_CX_coeff,Finset.powersetCard_one,Finset.sum_map]
  simp

theorem Vieta_scaled_coeff (A : Finset I) (a : I → R) {k : ℕ} (hk : k≤A.card) :
    (∏ i∈A, ((X : R[X][X])+C ((X : R[X])*C (a i)))).coeff k =
       (X : R[X])^(A.card-k) * C ((∏ i∈A, (1+C (a i)*X)).coeff (A.card-k)) := by
  rw [Finset.prod_X_add_C_coeff _ _ hk,prod_one_CX_coeff,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.prod_mul_distrib,Finset.prod_const,←map_prod,(Finset.mem_powersetCard.mp hS).2]

theorem h_times_chamber_coeff (A Q W : Finset I) (a : I → R) (hA : 2 ≤ A.card) :
    let P : R[X] := (∏ i∈A, ((X : R[X][X])+C ((X : R[X])*C (-a i)))).coeff 2
    let H : R[X] := P * X^Q.card * C (∏ i∈Q, a i) * (∏ i∈W, (1+C (-a i)*X))
    H.coeff (A.card-2+Q.card+1) =
      -(∏ i∈Q, a i) * (∏ i∈A, (1+C (-a i)*X)).coeff (A.card-2) * ∑ i∈W, a i := by
  dsimp only
  rw [Vieta_scaled_coeff A (fun i => -a i) hA]
  let r := A.card-2
  let c := (∏ i∈A, (1+C (-a i)*X)).coeff r
  let q := ∏ i∈Q, a i
  let p : R[X] := ∏ i∈W, (1+C (-a i)*X)
  change (X^r*C c * X^Q.card * C q * p).coeff (r+Q.card+1) = -q*c*∑ i∈W,a i
  rw [show (X^r*C c * X^Q.card * C q * p) = X^(r+Q.card)*(C (c*q)*p) by
        rw [pow_add,map_mul]; ring,
      coeff_X_pow_mul',coeff_C_mul]
  simp only [Nat.le_add_right,ite_true,Nat.add_sub_cancel_left]
  rw [show p.coeff 1 = ∑ i∈W, -a i from prod_one_CX_coeff_one _ _,Finset.sum_neg_distrib]
  ring

#print axioms h_times_chamber_coeff
end KiwiLean.Speyer.Structure
