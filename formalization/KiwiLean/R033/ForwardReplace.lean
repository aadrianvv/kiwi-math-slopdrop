import KiwiLean.R033.ZeroInitialMark
import KiwiLean.R033.InitialReplace

/-! Initial resampling changes exactly the low side of the cut. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM

theorem initialReplace_read (F : FBM (1/2)) {h k : ℕ} (size : firstDyadSite k ≤ h)
    (sg : Bool) (z x : DyadicWorld F) (t : ℝ) :
    wallRead F h sg (initialReplace k z x) t =
      wallRead F (firstDyadSite k) sg x t +
      physicalHalfRead F h (fun i => cutSign sg (z i).1) (cutClock k) true t := by
  let e := fun i => cutSign sg (initialReplace k z x i).1
  obtain ⟨eq,_,_⟩ := physical_split_clock F h e (cutClock k)
  rw [zeroInitial_low F size,wallRead,←eq]
  have lt (i) (hi : i < k) : ¬cutClock k ≤ cutClock i :=
    not_le.mpr (log_lt_log (actualStart_pos _) (actualStart_strictMono hi))
  have ge (i) (hi : ¬i < k) : cutClock k ≤ cutClock i :=
    log_le_log (actualStart_pos _) (actualStart_strictMono.monotone (le_of_not_gt hi))
  unfold physicalHalfRead splitRead
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;>
    by_cases small : i < k
  · simp only [e,initialReplace,ite_eq_left small]
  · simp [ge _ small]
  · simp [lt _ small]
  simp only [e,initialReplace,ite_eq_right small]

#print axioms initialReplace_read
end KiwiLean.R033
