import KiwiLean.R398.PeelDensity

/-!
# Boundary value at a retained mark off the replacement arc

A positive separation from the support of the boundary measure gives
a uniform integrable bound as the pole approaches the mark from the
disk. Thus (2) also holds at that boundary point.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.PositiveLog

open Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

variable {δ : ℝ} (L : PositiveLog δ)

def Away (b : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ᵐ t ∂L.measure, r ≤ dist (ray t) (ray b)

def integral (w : ℂ) := ∫ t, herglotzRieszKernel 0 w (ray t) ∂L.measure

theorem measurable (w : ℂ) : Measurable (fun t => herglotzRieszKernel 0 w (ray t)) := by
  simp_rw [herglotzRieszKernel_def,sub_zero]
  fun_prop

theorem bound {r t b : ℝ} (rp : 0 < r) (sep : r ≤ dist (ray t) (ray b))
    {w : ℂ} (le : ‖w‖ ≤ 1) (close : dist w (ray b) ≤ r/2) :
    ‖herglotzRieszKernel 0 w (ray t)‖ ≤ 2/(r/2) := by
  have cmp : r/2 ≤ ‖ray t-w‖ := by
    rw [← dist_eq_norm]
    linarith only [sep,close,dist_triangle (ray t) w (ray b)]
  rw [herglotzRieszKernel_def,sub_zero,sub_zero,norm_div]
  exact div_le_div₀ (by norm_num) ((norm_add_le (ray t) w).trans
    (by linarith only [le,ray_unit t])) (half_pos rp) cmp

theorem integrable {b : ℝ} (away : L.Away b) :
    Integrable (fun t => herglotzRieszKernel 0 (ray b) (ray t)) L.measure := by
  obtain ⟨r,rp,sep⟩ := away
  apply Integrable.mono' (integrable_const (2/(r/2))) (measurable _).aestronglyMeasurable
  filter_upwards [sep] with t ht
  exact bound rp ht (ray_unit b).le (by rw [dist_self];positivity)

theorem continuous {b : ℝ} (away : L.Away b) :
    ContinuousWithinAt L.integral (ball (0:ℂ) 1) (ray b) := by
  obtain ⟨r,rp,sep⟩ := away
  apply continuousWithinAt_of_dominated (μ := L.measure)
    (F := fun w t => herglotzRieszKernel 0 w (ray t))
    (Eventually.of_forall fun w => (measurable w).aestronglyMeasurable) _
    (integrable_const (2/(r/2)))
  · filter_upwards [sep] with t ht
    have ne : ray t - ray b ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (rp.trans_le ht))
    simp_rw [herglotzRieszKernel_def,sub_zero]
    exact ((continuousAt_const.add continuousAt_id).div
      (continuousAt_const.sub continuousAt_id) ne).continuousWithinAt
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (ray b) (half_pos rp))] with w hw close
    filter_upwards [sep] with t ht
    rw [mem_ball,dist_zero_right] at hw
    exact bound rp ht hw.le (mem_ball.mp close).le

theorem boundary {b : ℝ} (away : L.Away b) : L.integral (ray b) = L.H (ray b) := by
  have inCl : ray b ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right,ray_unit]
  have _ : NeBot (𝓝[ball (0:ℂ) 1] (ray b)) := mem_closure_iff_nhdsWithin_neBot.mp inCl
  have eq : L.integral =ᶠ[𝓝[ball (0:ℂ) 1] (ray b)] L.H := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact L.representation hw
  exact tendsto_nhds_unique (L.continuous away).tendsto
    ((L.regular.2 (ray b) inCl).mono subset_closure |>.tendsto.congr' eq.symm)

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.PositiveLog
