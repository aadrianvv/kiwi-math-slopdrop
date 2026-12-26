import KiwiLean.R406.SchottkyPeak

/-! Maximizing the derivative weighted by distance to a smaller disk boundary gives a uniform Bloch estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky

theorem derivative_bound {f : ℂ → ℂ} {r R C : ℝ} (rp : 0 < r) (rr : r < R)
    (df : DifferentiableOn ℂ f (ball 0 R)) (misses : Omits f R C)
    {z : ℂ} (hz : ‖z‖ ≤ r) : (r-‖z‖)*‖deriv f z‖ ≤ 64*C := by
  let F := fun w : ℂ => (r-‖w‖)*‖deriv f w‖
  have sm : closedBall (0:ℂ) r ⊆ ball 0 R := closedBall_subset_ball rr
  have c : ContinuousOn F (closedBall 0 r) :=
    (continuousOn_const.sub continuous_norm.continuousOn).mul
      ((df.deriv isOpen_ball).continuousOn.mono sm).norm
  obtain ⟨a,ha,win⟩ := (isCompact_closedBall (0:ℂ) r).exists_isMaxOn
    ⟨0,mem_closedBall_self rp.le⟩ c
  have b : F z ≤ F a := win (mem_closedBall_zero_iff.mpr hz)
  have cp : 0 ≤ C := by
    obtain ⟨_,h,_⟩ := misses 0
    exact (norm_nonneg _).trans h
  refine b.trans ?_
  by_cases fp : 0 < F a
  case neg => linarith
  let D := (r-‖a‖)/2
  have dp : 0 < D := by
    have := norm_nonneg (deriv f a)
    unfold D
    unfold F at fp
    exact half_pos (pos_of_mul_pos_left fp this)
  have space (w : ℂ) (hw : w ∈ ball a D) : D ≤ r-‖w‖ := by
    have H := norm_sub_norm_le w a
    rw [mem_ball,dist_eq_norm] at hw
    unfold D at *
    linarith
  have inside : ball a D ⊆ closedBall (0:ℂ) r := fun w hw =>
    mem_closedBall_zero_iff.mpr (by linarith [space w hw])
  have bd (w : ℂ) (hw : w ∈ ball a D) : ‖deriv f w‖ ≤ 2*‖deriv f a‖ := by
    apply le_of_mul_le_mul_left _ dp
    have L := (mul_le_mul_of_nonneg_right (space w hw) (norm_nonneg _)).trans (win (inside hw))
    unfold F at L
    unfold D at L ⊢
    linarith
  have hp := peak_bound dp df misses (inside.trans sm) bd
  unfold F
  unfold D at hp
  linarith

end Schottky
end KiwiLean.R406
