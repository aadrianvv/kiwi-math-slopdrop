import Mathlib.Algebra.BigOperators.Ring.Finset
import KiwiLean.S0047.NarrowGatedColumns
/-! In small-width cases a uniform density bound suffices for all Hall
cuts. This constructs real 0/1 column loads satisfying every colour sum,
not just a scalar test for a hypothetical allocation. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open Finset
open scoped BigOperators
variable {I J:Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem uniform_slot_fill (a:I→ℕ) (z:J→ℕ) {K:ℕ} (kp:0<K)
    (balance:(∑i,a i)=∑j,z j) (cap:∀j,z j≤K)
    (density:∀i,a i*K≤∑j,z j):
    ∃A:J→Finset I,(∀i,(univ.filter (fun j=>i∈A j)).card=a i) ∧ (∀j,(A j).card=z j):=by
  classical
  have rank (Q:Finset I):(∑i∈Q,a i)≤∑j:J,min (z j) Q.card:=by
    by_cases small:Q.card≤K
    · apply Nat.le_of_mul_le_mul_right _ kp
      calc
        (∑i∈Q,a i)*K=∑i∈Q,a i*K:=Finset.sum_mul ..
        _≤∑_i∈Q,∑j,z j:=sum_le_sum (fun i _=>density i)
        _=(∑j,z j)*Q.card:=by simp [Nat.mul_comm]
        _=∑j,z j*Q.card:=Finset.sum_mul ..
        _≤∑j,min (z j) Q.card*K:=by
          apply sum_le_sum;intro j _
          rcases le_total (z j) Q.card with h|h
          · rw [min_eq_left h];exact Nat.mul_le_mul_left _ small
          · rw [min_eq_right h,Nat.mul_comm Q.card K];exact Nat.mul_le_mul_right _ (cap j)
        _=(∑j,min (z j) Q.card)*K:=(Finset.sum_mul ..).symm
    · have eq:∀j,min (z j) Q.card=z j:=fun j=> min_eq_left ((cap j).trans (by omega))
      simp only [eq,←balance]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
  let zero:Fin 0→ℕ:=fun _=>0
  obtain ⟨_,A,_,sizes,bound,loads⟩:=NarrowGate.fill_gates zero a z (fun _=>0)
    (by simpa only [Finset.univ_eq_empty,Finset.sum_empty,Nat.zero_add] using balance)
    (fun P Q=>by simpa [zero] using rank Q)
  refine ⟨A,sizes,fun j=>?_⟩
  have e:=bound j
  have h:=loads j
  omega
#print axioms uniform_slot_fill
end
end KiwiLean.S0047.ColumnLR
