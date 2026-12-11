import KiwiLean.WeightEnumerator.Wave41_8Clause
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace KiwiLean.Wave41_8
open scoped BigOperators

theorem clause_filter {α R : Type*} [Fintype α] [Nonempty α] [CommRing R]
    (f u : Mask α) (x : R) :
    x^(weight (clauseEval f u 1 0))-x^(weight (clauseEval f u 1 1)) =
      if u=f then 0 else
        x^(2^(Fintype.card α-1)-1)*(1-x^(2^Fintype.card α)) := by
  classical
  have H := block_weight_exact f u
  by_cases h : u=f
  · rw [ite_eq_left h] at H ⊢
    rw [H.1,H.2,sub_self]
  · rw [ite_eq_right h] at H ⊢
    rw [H.1,H.2]
    have hpos : 0<2^(Fintype.card α-1) := by positivity
    have HP : 2^(Fintype.card α)=2*2^(Fintype.card α-1) := by
      have h := Nat.succ_pred_eq_of_pos (Fintype.card_pos (α:=α))
      conv_lhs => rw [←h]
      rw [pow_succ,Nat.mul_comm]
      rfl
    conv_lhs =>
      congr
      · skip
      · rw [show 3*2^(Fintype.card α-1)-1=(2^(Fintype.card α-1)-1)+2^(Fintype.card α) by omega,pow_add]
    ring

theorem signed_bit_sum {R : Type*} [CommRing R] (f : Bit → R) :
    (∑ y : Bit, (if y=0 then (1:R) else -1)*f y)=f 0-f 1 := by
  have H : (Finset.univ : Finset Bit) = {0,1} := by decide
  classical
  rw [H,Finset.sum_insert (by decide),Finset.sum_singleton]
  simp
  ring

theorem signed_clause_filter {α R : Type*} [Fintype α] [Nonempty α] [CommRing R]
    (f u : Mask α) (x : R) :
    (∑ y : Bit, (if y=0 then (1:R) else -1)*x^(weight (clauseEval f u 1 y))) =
      if u=f then 0 else x^(2^(Fintype.card α-1)-1)*(1-x^(2^Fintype.card α)) := by
  classical
  rw [signed_bit_sum,clause_filter]

#print axioms signed_clause_filter
end KiwiLean.Wave41_8
