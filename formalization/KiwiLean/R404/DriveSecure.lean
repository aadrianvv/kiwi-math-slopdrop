import KiwiLean.R404.DriveCore
import KiwiLean.R404.DriveRadius

/-! A deterministic safety margin in the starting chart for every
compact subdisk of the terminal chart, on the successful event. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric

theorem change_inj {V W : Set Site} (D : Pointed V) (E : Pointed W) (sub : W ⊆ V) :
    InjOn (D.change E) (ball 0 1) := by
  intro z hz w hw h
  have inv := inv_ne_zero D.nz
  have use {x : ℂ} (hx : x ∈ ball (0:ℂ) 1) :=
    D.right (subset_closure (tileRegion_mono sub (E.into (D.rotate hx))))
  have e := congrArg D.map (mul_left_cancel₀ inv h)
  rw [use hz,use hw] at e
  have q := congrArg E.project e
  rw [E.left (ball_subset_closedBall (D.rotate hz)),E.left (ball_subset_closedBall (D.rotate hw))] at q
  exact mul_left_cancel₀ D.nz q

namespace ChartPlan
variable {U : Set Site} {ε K A M b : ℝ} (P : ChartPlan U ε K A M b) (ω : Config)

theorem speed_at_zero (k : ℕ) :
    ‖deriv (back P ω 0 k) 0‖ = Real.exp (-(clock P ω k)) := by
  let D := P.charts P.first
  let E := chart P ω k
  have dp := D.toDiskMap.pos
  have ep := E.toDiskMap.pos
  change ‖deriv (D.change E) 0‖ = _
  rw [D.change_deriv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos ep dp),
    clock,time,(P.sound _).clock,neg_sub,Real.exp_sub,Real.exp_log (P.sound _).pos]
  have up : 0 < radius U := by rw [← P.sites];exact dp
  rw [Real.exp_log up]
  change _ / radius (P.view P.first).sites = _
  rw [P.sites]

theorem secure {r s T : ℝ} (sp : 0 < s) (rs : r < s) (ss : s ≤ 1)
    (small : s ≤ 1-3*ε^(1/2:ℝ)) (safe : shielded P ω)
    (late : clock P ω U.ncard ≤ T) (early : T < log (radius U)/2)
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    ball (back P ω 0 U.ncard z) (margin (Real.exp (-T)) r s) ⊆ actualCore P ω := by
  have base : Real.exp (-T) ≤ ‖deriv (back P ω 0 U.ncard) 0‖ := by
    rw [speed_at_zero,Real.exp_le_exp]
    exact neg_le_neg late
  have sub := nested P ω (Nat.zero_le U.ncard)
  have f := (chart P ω 0).smooth (chart P ω U.ncard) sub
  have inj := change_inj (chart P ω 0) (chart P ω U.ncard) sub
  refine (interior_margin (f:=back P ω 0 U.ncard) f.1 inj base
    sp rs ss hz).trans ?_
  exact (image_mono (ball_subset_ball small)).trans (lower P ω safe (late.trans_lt early))

end ChartPlan
#print axioms ChartPlan.secure

end
end KiwiLean.R404.Triangular.Drive
