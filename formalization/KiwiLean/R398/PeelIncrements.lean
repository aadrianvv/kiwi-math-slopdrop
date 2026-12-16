import KiwiLean.R398.PeelAnchor

/-!
# Pointwise consequences for normalized maps

An order correspondence and a small derivative defect suffice for
the existence of the continuous principal logarithm. A boundary
point either retained by the map or sent into a small neighborhood
of the tip also satisfies the required angular estimate.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary

open Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

theorem at_zero : direction 0 = 1 := by simp [formula]

theorem principal {x : ℝ} (h : |x| ≤ π) : |x| ≤ 2 * dist (direction x) 1 := by
  simpa only [sub_zero,at_zero] using lower (x := x) (y := 0) (by rwa [sub_zero])

theorem argument {z : ℂ} (hz : ‖z‖ = 1) : direction (Complex.arg z) = z := by
  rw [formula]
  simpa only [hz,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I z

theorem Small.quadratic {r h : ℝ} (s : Small r h) : 2*r ≤ h^2 := by
  have cmp := mul_le_mul_of_nonneg_right s.tiny (sq_nonneg h)
  linarith only [s.bound,cmp,sq_nonneg h]

namespace Move.Match

variable {r h : ℝ} {M : Move r} (B : M.Match)
include B

theorem slit (sm : Small r h) (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) :
    M.g z ∈ Complex.slitPlane := by
  have hd : DiffContOnCl ℂ (fun w => M.g w - 1) (ball 0 1) :=
    ⟨M.smooth.1.sub (differentiableOn_const _),M.smooth.2.sub continuousOn_const⟩
  have bd (w : ℂ) (hw : w ∈ frontier (ball (0:ℂ) 1)) : ‖M.g w - 1‖ ≤ 11*h := by
    rw [frontier_ball _ one_ne_zero,mem_sphere,dist_zero_right] at hw
    rw [← argument hw,M.distance]
    exact B.displacement sm _
  have bound : ‖M.g z - 1‖ ≤ 11*h :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd bd
      (by rwa [closure_ball _ one_ne_zero])
  have cmp := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans bound)
  rw [Complex.sub_re,Complex.one_re] at cmp
  exact Or.inl (by linarith only [cmp,sm.tiny])

theorem retained (sm : Small r h) {a b : ℝ} (branch : |b-a| ≤ π)
    (same : M.F (direction b) = direction a) : |b-a| ≤ 22*h := by
  have cmp := B.displacement sm b
  rw [same,dist_comm] at cmp
  linarith only [cmp,lower branch]

theorem replaced (sm : Small r h) {t : ℝ} (branch : |t| ≤ π)
    (close : dist (M.F (direction t)) 1 ≤ r) : |t| ≤ 24*h := by
  have cmp := dist_triangle (direction t) (M.F (direction t)) 1
  rw [dist_comm (direction t) (M.F (direction t))] at cmp
  linarith only [cmp,principal branch,B.displacement sm t,close,sm.le]

end Move.Match
end
end KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary
