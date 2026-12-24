import KiwiLean.S0012.SpineOffsetTilt

/-! Exact residue-class partition of finite occupation counts. Choosing
an offset after observing a path is handled by a finite union bound,
not by treating that offset as independent. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

theorem sum_block_indices (f : ℕ→ℕ) (n j : ℕ) :
    ∑ l∈Finset.range j,∑ s∈Finset.range n,f (s+(l+1)*n) =
      ∑ q∈Finset.range (j*n),f (q+n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ,ih,Nat.succ_mul,Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    ring

theorem residue_counts_le_total (D : Set Tree) (n j : ℕ) (T : Tree) (v : Address)
    (h : (j+1)*n≤v.length) :
    ∑ s∈Finset.range n,offsetCount D n s j T v ≤
      ∑ k∈Finset.range v.length,if below T (v.take k)∈D then 0 else 1 := by
  let f (k : ℕ) : ℕ := if below T (v.take k)∈D then 0 else 1
  simp_rw [offsetCount_indices]
  change (∑ s∈Finset.range n,∑ l∈Finset.range j,f (s+(l+1)*n))≤∑ k∈Finset.range v.length,f k
  rw [Finset.sum_comm,sum_block_indices]
  have H := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (f:=f) (fun _ _ _=>Nat.zero_le _)
  rw [Nat.succ_mul,add_comm (j*n),Finset.sum_range_add] at H
  have E : (∑ q∈Finset.range (j*n),f (q+n))=(∑ q∈Finset.range (j*n),f (n+q)) := by
    apply Finset.sum_congr rfl; intro q _; rw [add_comm q n]
  rw [E]
  exact (Nat.le_add_left _ _).trans H

theorem some_low_residue (D : Set Tree) (n j : ℕ) (hn : 0<n)
    (T : Tree) (v : Address) (h : (j+1)*n≤v.length) (a : ℝ)
    (hTotal : (∑ k∈Finset.range v.length,if below T (v.take k)∈D then (0:ℕ) else 1 : ℕ)≤
      a*(j:ℝ)*(n:ℝ)) :
    ∃ s<n,(offsetCount D n s j T v:ℝ)≤a*(j:ℝ) := by
  by_contra! hAll
  have H : (∑ s∈Finset.range n,a*(j:ℝ)) < ∑ s∈Finset.range n,(offsetCount D n s j T v:ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact Finset.nonempty_range_iff.mpr hn.ne'
    · intro s hs
      exact hAll s (Finset.mem_range.mp hs)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at H
  have B : (∑ s∈Finset.range n,(offsetCount D n s j T v:ℝ))≤
      (∑ k∈Finset.range v.length,if below T (v.take k)∈D then (0:ℕ) else 1 : ℕ) := by
    exact_mod_cast residue_counts_le_total D n j T v h
  nlinarith [B.trans hTotal]

#print axioms sum_block_indices
#print axioms residue_counts_le_total
#print axioms some_low_residue
end
end KiwiLean.S0012
