import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic

/-! Any subset of the staircase colours of size t has total demand
bounded by the t leading rows. No sorted-subset oracle is needed. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped BigOperators Classical

def demandPrefix (m k:ℕ):ℕ:=∑i:Fin k,(m-i.val)

theorem demandPrefix_mono (m:ℕ):Monotone (demandPrefix m):=by
  apply monotone_nat_of_le_succ;intro k
  change (∑i:Fin k,(m-i.val))≤∑i:Fin (k+1),(m-i.val)
  rw [Fin.sum_univ_castSucc]
  exact Nat.le_add_right _ _

theorem subset_demand (m:ℕ) {n:ℕ} (S:Finset (Fin n)):
    (∑i∈S,(m-i.val))≤demandPrefix m S.card:=by
  let e:=S.orderIsoOfFin (k:=S.card) rfl
  have E:(∑i∈S,(m-i.val))=∑i:Fin S.card,(m-(e i).val.val):=by
    rw [←sum_attach];exact (Equiv.sum_comp e.toEquiv (fun j:S=>m-j.val.val)).symm
  have below:∀(i:ℕ) (hi:i<S.card),i≤(e ⟨i,hi⟩).val.val:=by
    intro i;induction i with
    | zero=>intro hi;exact Nat.zero_le _
    | succ i ih=>
      intro hi
      have h:i<S.card:=by omega
      have lt:(e ⟨i,h⟩).val.val<(e ⟨i+1,hi⟩).val.val:=e.strictMono (show (⟨i,h⟩:Fin S.card)<⟨i+1,hi⟩ from Nat.lt_succ_self i)
      exact Nat.succ_le_of_lt ((ih h).trans_lt lt)
  rw [E];exact sum_le_sum (fun i _=>Nat.sub_le_sub_left (below i.val i.isLt) _)

theorem split_subset_demand (m:ℕ) {j k:ℕ} (P:Finset (Fin j)) (Q:Finset (Fin k)):
    (∑i∈P,(m-i.val))+(∑i∈Q,(m-(j+i.val)))≤demandPrefix m (P.card+Q.card):=by
  let S:Finset (Fin (j+k)):=(P.disjSum Q).map finSumFinEquiv.toEmbedding
  have size:S.card=P.card+Q.card:=by simp [S]
  have read:(∑i∈S,(m-i.val))=(∑i∈P,(m-i.val))+(∑i∈Q,(m-(j+i.val))):=by
    simp [S,sum_disjSum,Fin.natAdd]
  rw [←read,←size];exact subset_demand m S

#print axioms split_subset_demand
end
end KiwiLean.S0047.NarrowGate
