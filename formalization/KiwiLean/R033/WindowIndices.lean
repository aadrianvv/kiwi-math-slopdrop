import KiwiLean.R033.ReverseWindowChain

/-! A moving split below every fixed reverse cut can be placed below
a single diverging sequence of complete cuts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem reverse_split_indices {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (s : ℝ) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ᶠ n in atTop,
      0 < m n ∧ b n ≤ exp (reverseClock s (m n)) := by
  let S n := (Finset.range (n+1)).filter (fun j => b n ≤ exp (reverseClock s j))
  let m n := (S n).sup id
  have large : Tendsto m atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop j,hb.eventually (gt_mem_nhds (exp_pos (reverseClock s j)))]
      with n jn hn
    have mem : j ∈ S n := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le jn),le_of_lt hn⟩
    exact Finset.le_sup (f:=id) mem
  refine ⟨m,large,?_⟩
  filter_upwards [large.eventually_ge_atTop 1,
    hb.eventually (gt_mem_nhds (exp_pos (reverseClock s 0)))] with n big hn
  have ne : (S n).Nonempty := ⟨0,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),le_of_lt hn⟩⟩
  obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup (S n) ne id
  refine ⟨big,?_⟩
  rw [show m n = i from eq]
  exact (Finset.mem_filter.mp hi).2

#print axioms reverse_split_indices
end KiwiLean.R033
