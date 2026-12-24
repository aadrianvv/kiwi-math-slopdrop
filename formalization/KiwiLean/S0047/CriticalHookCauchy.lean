import KiwiLean.S0047.CriticalHookExactCount
import KiwiLean.S0047.PartitionSums
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A short way round the involution/RSK symmetry step: use Cauchy--Schwarz
on the squares of the irreducible dimensions. The cardinality of all
compositions suffices except at r=8, where we certify p(8)=22. -/
namespace KiwiLean.S0047.CriticalHook
open Finset
noncomputable section
open scoped Classical

def partitionBound (r : ℕ) := if r=8 then 22 else 2^(r-1)
def dimEnvelope (r : ℕ) := Nat.sqrt (partitionBound r*r.factorial)
def cauchyTrace (m : ℕ) :=
  ((List.range m).map fun r=>dimEnvelope r*armBudget m r).sum

set_option maxRecDepth 10000 in
theorem partitionEight : Fintype.card (Nat.Partition 8)=22 := by
  have H:=sum_partition_rows (A:=ℕ) 8 (fun _=>1)
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_one] at H
  rw [←H]
  norm_num [partitionRows]

theorem card_partition_bound (r : ℕ) : Fintype.card (Nat.Partition r) ≤ partitionBound r := by
  by_cases e:r=8
  · subst r
    simp [partitionBound,partitionEight]
  · rw [partitionBound,ite_eq_right e,←composition_card]
    exact Fintype.card_le_of_surjective (Nat.Partition.ofComposition r) Nat.Partition.ofComposition_surj

theorem dimension_sum_sq {r : ℕ} (f : Nat.Partition r → ℕ)
    (orth : ∑p,f p^2 ≤ r.factorial) :
    (∑p,f p)^2 ≤ partitionBound r*r.factorial := by
  have H:=Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R:=ℕ) univ
    (r:=f) (f:=fun _=>1) (g:=fun p=>f p ^ 2)
    (fun _ _=>Nat.zero_le _) (fun _ _=>Nat.zero_le _) (fun _ _=>by simp)
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_one] at H
  exact H.trans (Nat.mul_le_mul (card_partition_bound r) orth)

theorem dimension_sum_le {r : ℕ} (f : Nat.Partition r → ℕ)
    (orth : ∑p,f p^2 ≤ r.factorial) : (∑p,f p) ≤ dimEnvelope r :=
  Nat.le_sqrt'.2 (dimension_sum_sq f orth)

set_option maxHeartbeats 800000 in
theorem finite_cauchy_margin {m : ℕ} (a : 8≤m) (b : m≤27) :
    2*cauchyTrace m < m.factorial := by
  interval_cases m <;> decide +kernel

/-- The actual number of self-conjugate subshapes and the dimensions on each
degree give strictly less than m!/2, without counting involutive permutations.
The only representation-theoretic input here is the sum of squares. -/
theorem finite_second_moment_gap {m : ℕ} (a:8≤m) (b:m≤27)
    (f : (r:ℕ) → Nat.Partition r → ℕ)
    (orth : ∀r<m, ∑p,f r p^2 ≤ r.factorial) :
    2*(∑r : Fin m,(∑p,f r p)*Fintype.card (SelfAt m r)) < m.factorial := by
  have E : (∑r : Fin m,(∑p,f r p)*Fintype.card (SelfAt m r)) ≤ cauchyTrace m := by
    calc
      _ ≤ ∑r : Fin m,dimEnvelope r*armBudget m r :=
        Finset.sum_le_sum (fun r _=>Nat.mul_le_mul (dimension_sum_le _ (orth r r.isLt)) (exact_self_count r.isLt))
      _ = _ := by
        rw [Fin.sum_univ_eq_sum_range (fun r=>dimEnvelope r*armBudget m r)]
        exact (list_mass _ m).symm
  exact (Nat.mul_le_mul_left 2 E).trans_lt (finite_cauchy_margin a b)

#print axioms partitionEight
#print axioms dimension_sum_le
#print axioms finite_second_moment_gap
end
end KiwiLean.S0047.CriticalHook
