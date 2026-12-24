import KiwiLean.R404.PivotalAnchor

/-! # The chart is nearly linear at its center

Schwarz applied first to the chart, then to its divided difference,
controls the direction of a short straight lattice leg. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

variable {V : Set Site} (D : DiskMap V)

include D in
theorem center_room : ball (0:ℂ) (radius V / 1024) ⊆ tileRegion V := by
  simpa only [DiskMap.depth,D.back_zero,norm_zero,sub_zero,one_rpow,mul_one] using
    D.lower_ball D.origin

theorem project_error {z : ℂ} (hz : ‖z‖ < radius V / 1024) :
    dist (D.project z) (z / (radius V:ℂ)) ≤ 2097152 * (‖z‖ / radius V)^2 := by
  let r := radius V / 1024
  have pos := D.pos
  have rp : 0 < r := by unfold r;positivity
  have hz' : z ∈ ball (0:ℂ) r := by rwa [mem_ball,dist_zero_right]
  have sub := D.back.1.mono (center_room D)
  have bound : MapsTo D.project (ball (0:ℂ) r) (closedBall (D.project 0) 1) := by
    rw [D.back_zero]
    exact fun _ hx => ball_subset_closedBall (D.onto (center_room D hx))
  let g := dslope D.project 0
  have diff : DifferentiableOn ℂ g (ball (0:ℂ) r) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ rp)).mpr sub
  have norm {w : ℂ} (hw : w ∈ ball (0:ℂ) r) : ‖g w‖ ≤ 1/r :=
    Complex.norm_dslope_le_div_of_mapsTo_ball sub bound hw
  have cap : MapsTo g (ball (0:ℂ) r) (closedBall (g 0) (2/r)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm]
    refine (norm_sub_le _ _).trans ((add_le_add (norm hw) (norm (mem_ball_self rp))).trans_eq (by ring))
  have sch := Complex.dist_le_div_mul_dist_of_mapsTo_ball diff cap hz'
  rw [dist_zero_right,dist_eq_norm] at sch
  have eq : z * (g z - g 0) = D.project z - z / (radius V:ℂ) := by
    have mul := sub_smul_dslope D.project 0 z
    rw [sub_zero,D.back_zero,sub_zero,smul_eq_mul] at mul
    rw [mul_sub,mul,show g 0 = _ from (dslope_same D.project 0),D.deriv_project,div_eq_mul_inv]
  rw [dist_eq_norm,← eq,norm_mul]
  refine (mul_le_mul_of_nonneg_left sch (norm_nonneg _)).trans_eq ?_
  unfold r
  ring

def legRatio : ℝ := 1/100000000

theorem legRatio_pos : 0 < legRatio := by norm_num [legRatio]

theorem leg_error {z : ℂ} (hz : ‖z‖ ≤ legRatio * radius V) :
    z ∈ tileRegion V ∧ dist (D.project z) (z / (radius V:ℂ)) ≤ ‖z‖ / radius V / 16 ∧
    ‖D.project z‖ ≤ 1/10 := by
  have rp := D.pos
  have inside : ‖z‖ < radius V/1024 := by unfold legRatio at hz;linarith
  have cmp := project_error D inside
  have low := div_nonneg (norm_nonneg z) rp.le
  have le := (div_le_iff₀ rp).mpr hz
  have e : dist (D.project z) (z / (radius V:ℂ)) ≤ ‖z‖ / radius V / 16 := by
    unfold legRatio at le
    nlinarith only [cmp,mul_le_mul_of_nonneg_right le low]
  refine ⟨center_room D (by rwa [mem_ball,dist_zero_right]),e,?_⟩
  have t := dist_triangle (D.project z) (z / (radius V:ℂ)) 0
  rw [dist_zero_right,dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp] at t
  unfold legRatio at le
  linarith only [t,le,e]

#print axioms leg_error
end KiwiLean.R404.Triangular.PivotalAngle
