import KiwiLean.R404.RingWhitneyInverse
/-! # Uniform *relative* Whitney rooms right up to a rough boundary

Normalized distance to the unit circle is exchanged for actual Euclidean
clearance of the image. No global chart constant blows up here: the
two numerical factors work for every interior center of every tiled
domain. This is a geometric input for a boundary collar, not a
percolation crossing law for that collar. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Real KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop KiwiLean.R398.Arm.Transform.Stop.Cardy
open KiwiLean.R398.Arm.Transform.Stop.Peel

theorem whitney_room {V : Set Site} (D : DiskMap V) {u : ℂ} (hu : ‖u‖<1)
    {a : ℝ} (ap : 0<a) (small : a≤1/2048) :
    ball (D.map u) (a*clearance V (D.map u)/4096) ⊆ D.map '' ball u (a*(1-‖u‖)) ∧
    D.map '' ball u (a*(1-‖u‖)) ⊆ ball (D.map u) (4096*a*clearance V (D.map u)) := by
  have ub := mem_ball_zero_iff.mpr hu
  have inside := D.into ub
  have cp := D.clearance_pos inside
  have hp := sub_pos.mpr hu
  have calc0 := fun l => @whitney_scalar a (1-‖u‖) (clearance V (D.map u)) l ap small hp cp
  constructor
  · intro z hz
    obtain ⟨left,near,price⟩ := (calc0 _).1 (mem_ball.mp hz)
    have zIn := clearance_ball V (D.map u) (mem_ball.mpr left)
    have step := project_relative_nearest D inside near
    rw [D.left (ball_subset_closedBall ub)] at step
    exact ⟨D.project z,mem_ball.mpr (step.trans_lt price),D.right (subset_closure zIn)⟩
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨near,price⟩ := (calc0 _).2 (mem_ball.mp hw)
    exact mem_ball.mpr ((D.map_relative hp (by linarith only : ‖u‖+(1-‖u‖)≤1) near).trans_lt price)

#print axioms whitney_room
end KiwiLean.R404.RingTransfer
