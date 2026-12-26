import KiwiLean.R033.JumpKernel
import KiwiLean.R033.JumpMonotone

/-! A symmetric monotone mass function on the integers has total variation twice its central weight. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem jump_variation {h : ℝ} (hp : 0 < h) :
    HasSum (fun i : ℤ => |jumpWeight h i.natAbs - jumpWeight h (i+1).natAbs|)
      (2 * jumpWeight h 0) := by
  let w := fun i : ℤ => jumpWeight h i.natAbs
  have sm : Summable w := (jumpWeight_sum hp).summable
  have shift : Summable (fun i => w (i+1)) :=
    sm.comp_injective (fun i j e => add_right_cancel e)
  have tv := (sm.sub shift).abs
  have H := tv.hasSum.nat_add_neg_add_one
  have id (n : ℕ) :
      |w n - w (n+1)| + |w (-(n+1)) - w (-(n+1)+1)| =
      2 * (jumpWeight h n - jumpWeight h (n+1)) := by
    have le := jumpWeight_mono hp (Nat.le_succ n)
    rw [show -(↑n+1:ℤ)+1 = -↑n by ring]
    simp only [w,Int.natAbs_neg,Int.natAbs_natCast,← Nat.cast_add_one,
      abs_of_nonneg (sub_nonneg.mpr le),abs_of_nonpos (sub_nonpos.mpr le)]
    ring
  have lim : Tendsto (jumpWeight h) atTop (𝓝 0) := by
    have sn : Summable (fun n : ℕ => w n) := sm.comp_injective Nat.cast_injective
    simpa [w] using sn.tendsto_atTop_zero
  have lim' : Tendsto (fun n : ℕ => 2 * (jumpWeight h 0 - jumpWeight h n)) atTop
      (𝓝 (2 * jumpWeight h 0)) := by
    simpa only [sub_zero] using (lim.const_sub (jumpWeight h 0)).const_mul 2
  have limSum := H.tendsto_sum_nat
  simp only [id,← Finset.mul_sum,Finset.sum_range_sub'] at limSum
  rw [←tendsto_nhds_unique limSum lim']
  exact tv.hasSum

#print axioms jump_variation
end KiwiLean.R033
