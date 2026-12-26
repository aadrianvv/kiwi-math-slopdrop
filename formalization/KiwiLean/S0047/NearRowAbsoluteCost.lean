import KiwiLean.S0047.NearRowRimCapacity

/-! Absolute character estimate, using the number of literal children only once per cycle.
The parent area at each step is the exact sum of the remaining cycle lengths. -/
namespace KiwiLean.S0047.NearRow
open Finset YoungDiagram

/-- Large cycles meeting the first row cost one; shorter cycles cost at most remaining area/r. -/
def rimCost (q : ℕ) : List ℕ→ℕ
  | [] => 1
  | k::s => (if q<k then 1 else (k+s.sum)/k) * rimCost q s

/-- On every genuine input diagram the finite rim product is a rigorous upper bound. -/
theorem true_rim_cost (q : ℕ) (c : List ℕ) (μ : YoungDiagram)
    (positive : ∀j∈c,0<j) (size : μ.card=c.sum) (low : gate μ≤q) :
    |mnRows μ.rowLens c|≤(rimCost q c:ℤ) := by
  induction c generalizing μ with
  | nil => simp only [mnRows,rimCost,Nat.cast_one]; split <;> norm_num
  | cons k s ih =>
    have kp : 0<k := positive k List.mem_cons_self
    have ps : ∀j∈s,0<j := fun j hj=>positive j (List.mem_cons_of_mem k hj)
    have E : μ.card=k+s.sum := by simpa only [List.sum_cons] using size
    by_cases large : q<k
    · rw [rimCost,ite_eq_left large,one_mul]
      exact long_step E low large (rimCost q s) (fun ν hν hq=>ih ν ps hν hq)
    · have V := (mem_partitionRows _ _ _).mp (rowLens_in_partitionRows μ)
      rw [E] at V
      have N : (endPairs μ.rowLens k).card≤(k+s.sum)/k := (Nat.le_div_iff_mul_le kp).mpr (E ▸ actual_rim_capacity μ k)
      rw [mnRows_eq_sparse _ _ _ V,sparse_endpoints s E mnRows,rimCost,ite_eq_right large,Nat.cast_mul]
      calc
        _ ≤ ∑ z∈endPairs μ.rowLens k,|(-1:ℤ)^(z.2-z.1) * mnRows (stripRowsAt μ.rowLens k z.1 z.2) s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _z∈endPairs μ.rowLens k,(rimCost q s:ℤ) := by
          apply Finset.sum_le_sum
          intro z hz
          obtain ⟨ν,A,R,_,S⟩:=rim_of_endpoint μ (mem_range.mp (mem_product.mp (mem_filter.mp hz).1).2) (mem_filter.mp hz).2
          rw [A,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
          exact ih ν ps (by omega) ((gate_mono R.le).trans low)
        _ ≤ _ := by
          rw [Finset.sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast N) (Int.natCast_nonneg _)

/-- Ordinary small terminal: there is no long-cycle proviso when the gate is increased. -/
def terminalCost : List ℕ → ℕ
  | [] => 1
  | k::s => ((k+s.sum)/k) * terminalCost s

theorem trim_sorted (q : ℕ) {c : List ℕ} (sort : c.SortedGE) :
    rimCost q c=terminalCost (c.filter (fun j=>decide (j≤q))) := by
  induction c with
  | nil => rfl
  | cons k s ih =>
    have ⟨great,rest⟩:=List.sortedGE_cons.mp sort
    by_cases large : q<k
    · have notsmall : ¬k≤q := by omega
      simp only [rimCost,large,ite_true,one_mul,List.filter_cons,notsmall,decide_false,Bool.false_eq_true,ite_false]
      exact ih rest
    · have small : k≤q := by omega
      have keep : s.filter (fun j=>decide (j≤q))=s := List.filter_eq_self.mpr fun j h=>decide_eq_true ((great j h).trans small)
      have I:=ih rest
      rw [keep] at I
      simp only [rimCost,large,ite_false,List.filter_cons,small,decide_true,ite_true,terminalCost,keep,I]

#print axioms true_rim_cost
#print axioms trim_sorted
end KiwiLean.S0047.NearRow
