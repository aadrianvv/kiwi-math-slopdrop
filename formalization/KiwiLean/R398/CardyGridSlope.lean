import KiwiLean.R398.CardyGridData

/-!
# From bounded-scale midpoint variation to small anti-slope

The two relevant midpoints are inside a physical ball of radius two.
No comparison of boundary marks is used for this estimate.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

variable {V : Set Site} {D : Pointed V} {ξ K : ℝ} {w : ℂ}
  {F : ℂ → ℂ} {P : Site → ℂ}

theorem zone_room (q : Budget ξ (radius V)) (hz : w ∈ zone D ξ) :
    ball w (physical ξ (radius V)) ⊆ tileRegion V :=
  (ball_subset_ball (by linarith only [zone_lower D q hz,q.depth_pos])).trans
    (clearance_ball V w)

theorem midpoint_near {x y : Site} (e : adjacent x y) (le : dist w (center x) ≤ 1) :
    dist (middle x y) w ≤ 2 := by
  have cmp := dist_triangle (middle x y) (center x) w
  rw [middle_half e,dist_comm (center x) w] at cmp
  linarith only [le,cmp]

theorem scale_two (q : Budget ξ (radius V)) (kp : 0 ≤ K) :
    5*(K*(2/physical ξ (radius V))^ξ) ≤ 10*K*(physical ξ (radius V))^(-ξ) := by
  rw [div_rpow (by norm_num) q.depth_pos.le,rpow_neg q.depth_pos.le]
  have two := (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) q.sub).trans_eq
    (Real.rpow_one _)
  have dp := q.depth_pos
  calc
    _ ≤ 5*(K*(2/physical ξ (radius V)^ξ)) := by gcongr
    _ = _ := by ring

theorem Integrates.density_bound (p : Integrates V F P) (dom : Domain V)
    (q : Budget ξ (radius V)) (ctrl : InteriorControl V F ξ K) (kp : 0 ≤ K)
    (D : Pointed V) (w : ℂ) :
    ‖density D ξ dom P w‖ ≤ 10*K*(physical ξ (radius V))^(-ξ) := by
  by_cases hw : w ∈ live D ξ
  · obtain ⟨hz,f,h⟩ := hw
    have inside := Face.internal q hz h.closed
    have a : InteriorMid V (middle f.p f.northEnd) :=
      ⟨_,inside.1,_,inside.2.2,f.adj₂,rfl⟩
    have b : InteriorMid V (middle f.p f.eastEnd) :=
      ⟨_,inside.1,_,inside.2.1,f.adj₁,rfl⟩
    have near := f.close h.closed
    have cmp := ctrl 2 (physical ξ (radius V)) le_rfl
      (by linarith only [q.sample_large,q.sample_small]) w (zone_room q hz) _ _ a b
      (midpoint_near f.adj₂ near) (midpoint_near f.adj₁ near)
    rw [density_at dom P q hz h]
    exact (p.slope inside cmp).trans (scale_two q kp)
  rw [density,indicator_of_notMem hw,norm_zero]
  have dp := q.depth_pos
  positivity

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid
