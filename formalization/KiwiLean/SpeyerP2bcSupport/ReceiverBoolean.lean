module

public import KiwiLean.SpeyerP2bcSupport.ReceiverUnion
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open scoped BigOperators Classical

theorem alternating_share_choose (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), (n.choose k:ℝ) * ((-1:ℝ)^k/(k+1))) = 1/(n+1:ℝ) := by
  have H (k : ℕ) : (n+1:ℝ)*(n.choose k:ℝ)*((-1:ℝ)^k/(k+1)) =
      ((n+1).choose (k+1):ℝ)*(-1:ℝ)^k := by
    have H := Nat.add_one_mul_choose_eq n k
    have E : (n+1:ℝ)*(n.choose k:ℝ) = ((n+1).choose (k+1):ℝ)*(k+1:ℝ) := by exact_mod_cast H
    rw [E]
    field_simp
  have A : (∑ k ∈ Finset.range (n+2), ((-1:ℝ)^k*((n+1).choose k :ℝ))) = 0 := by
    exact_mod_cast (Int.alternating_sum_range_choose_of_ne (n:=n+1) (by omega))
  rw [Finset.sum_range_succ',pow_zero,Nat.choose_zero_right,Nat.cast_one,one_mul] at A
  have B : (∑ k ∈ Finset.range (n+1), ((n+1).choose (k+1):ℝ)*(-1:ℝ)^k)=1 := by
    simp only [pow_succ, mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib] at A
    have C : (∑ k ∈ Finset.range (n+1), ((-1:ℝ)^k*((n+1).choose (k+1):ℝ))) =
        (∑ k ∈ Finset.range (n+1), ((n+1).choose (k+1):ℝ)*(-1:ℝ)^k) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [C] at A
    linarith
  apply (eq_div_iff (by positivity : (n+1:ℝ) ≠ 0)).mpr
  rw [mul_comm,Finset.mul_sum]
  simp_rw [←mul_assoc,H]
  exact B

theorem boolean_receiver_share {α : Type*} (T : Finset α) (weight : ℝ) :
    (∑ X ∈ T.powerset, weight * ((-1:ℝ)^X.card/(X.card+1))) =
      weight/(T.card+1) := by
  rw [←Finset.mul_sum,Finset.sum_powerset_apply_card (fun k : ℕ => (-1:ℝ)^k/(k+1))]
  simp only [nsmul_eq_mul,alternating_share_choose]
  ring

theorem boolean_receiver_nonnegative {α : Type*} (T : Finset α) (weight : ℝ) (hw : 0 ≤ weight) :
    0 ≤ ∑ X ∈ T.powerset, weight * ((-1:ℝ)^X.card/(X.card+1)) := by
  rw [boolean_receiver_share]
  positivity

#print axioms boolean_receiver_nonnegative
end KiwiLean.Speyer.Structure.Penultimate
