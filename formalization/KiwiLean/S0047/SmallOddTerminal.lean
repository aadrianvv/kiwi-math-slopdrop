import KiwiLean.S0047.FiniteTenSpectrum

/-! Distinct odd cycle sizes up to six form one of eight subcollections of
{1,3,5}. The terminal bound at all Spechts is an actual check in degrees ≤9. -/
namespace KiwiLean.S0047.NearRow
open Finset YoungDiagram

private def eligible (c : List ℕ) := decide c.Nodup && c.all (fun i=> decide (Odd i ∧ i≤6))
private def terminalCheck (n : ℕ) := (quickPartitionRows n n).all fun c =>
  !(eligible c) || (quickPartitionRows n n).all fun u=>decide (|tenChar u c|≤1)

set_option maxHeartbeats 0 in
private theorem small_table (n : ℕ) (h : n≤9) : terminalCheck n = true := by
  interval_cases n <;> decide +kernel

theorem small_odd_terminal {c : List ℕ} {μ : YoungDiagram} (size : μ.card=c.sum)
    (sorted : c.SortedGE) (nd : c.Nodup) (odd : ∀i∈c,Odd i) (small : ∀i∈c,i≤6) :
    |mnRows μ.rowLens c|≤1 := by
  have opt : c.toFinset⊆({1,3,5}:Finset ℕ) := by
    intro i hi
    have hp := List.mem_toFinset.mp hi
    obtain ⟨w,hw⟩:=odd i hp
    have B:=small i hp
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have S : c.sum≤9 := calc
    _ = ∑i∈c.toFinset,i := by simpa using (List.sum_toFinset id nd).symm
    _ ≤ ∑i∈({1,3,5}:Finset ℕ),i := Finset.sum_le_sum_of_subset opt
    _ = 9 := by decide
  have hc : c ∈ partitionRows c.sum c.sum := (mem_partitionRows _ _ _).mpr ⟨rfl,sorted,
    fun i hi => ⟨by obtain ⟨w,hw⟩:=odd i hi;omega,List.le_sum_of_mem hi⟩⟩
  have hu : μ.rowLens∈partitionRows c.sum c.sum := size ▸ rowLens_in_partitionRows μ
  have ok : eligible c=true := by
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    exact ⟨nd,fun i hi=>⟨odd i hi,small i hi⟩⟩
  have TS:=small_table c.sum S
  unfold terminalCheck at TS
  simp only [quickPartitionRows_eq] at TS
  have T:=List.all_eq_true.mp TS c hc
  simp only [ok,Bool.not_true,Bool.false_or] at T
  rw [←tenChar_eq_mnRows (by omega) hc hu]
  exact of_decide_eq_true (List.all_eq_true.mp T _ hu)

#print axioms small_odd_terminal
end KiwiLean.S0047.NearRow
