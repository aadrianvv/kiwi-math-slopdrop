import Mathlib.Algebra.BigOperators.Fin
import KiwiLean.S0047.EnlargedTwistedSlimHall
/-! In the low-W4 edge regime all residual columns except the first
have size at most two. Every Hall cut is either a singleton or is paid
for by one strictly positive cell for each omitted colour. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open Finset
open scoped BigOperators
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem edge_slot_fill {w:ℕ} (a:I→ℕ) (z:Fin (w+1)→ℕ)
    (balance:(∑i,a i)=∑j,z j) (pos:∀i,0<a i)
    (first:z 0≤Fintype.card I) (rest:∀j:Fin w,z j.succ≤2)
    (mass:∀i,2*a i+z 0≤∑j,z j):
    ∃A:Fin (w+1)→Finset I,(∀i,(univ.filter (fun j=>i∈A j)).card=a i) ∧ (∀j,(A j).card=z j):=by
  classical
  have rank (Q:Finset I):(∑i∈Q,a i)≤∑j,min (z j) Q.card:=by
    by_cases empty:Q.card=0
    · have h:Q=∅:=Finset.card_eq_zero.mp empty
      subst Q;simp
    by_cases one:Q.card=1
    · obtain ⟨i,rfl⟩:=Finset.card_eq_one.mp one
      have T:(∑j:Fin w,z j.succ)≤2*∑j:Fin w,min (z j.succ) 1:=by
        rw [Finset.mul_sum]
        apply sum_le_sum;intro j _;have h:=rest j;omega
      have H:=mass i
      rw [Fin.sum_univ_succ] at H
      simp only [Finset.sum_singleton,Finset.card_singleton,Fin.sum_univ_succ]
      omega
    · have L:=Q.sum_add_sum_compl a
      have C:Qᶜ.card≤∑i∈Qᶜ,a i:=by
        calc _=∑_i∈Qᶜ,(1:ℕ):=by simp
             _≤_:=sum_le_sum (fun i _=>pos i)
      rw [Finset.card_compl] at C
      have tail:∀j:Fin w,min (z j.succ) Q.card=z j.succ:=
        fun j=>min_eq_left ((rest j).trans (by omega))
      rw [balance,Fin.sum_univ_succ] at L
      rw [Fin.sum_univ_succ]
      simp only [tail]
      omega
  let zero:Fin 0→ℕ:=fun _=>0
  obtain ⟨_,A,_,sizes,bound,loads⟩:=NarrowGate.fill_gates zero a z (fun _=>0)
    (by simpa only [Finset.univ_eq_empty,Finset.sum_empty,Nat.zero_add] using balance)
    (fun P Q=>by simpa [zero] using rank Q)
  refine ⟨A,sizes,fun j=>?_⟩
  have e:=bound j
  have h:=loads j
  omega
#print axioms edge_slot_fill
end
end KiwiLean.S0047.ColumnLR
