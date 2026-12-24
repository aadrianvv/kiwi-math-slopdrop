import KiwiLean.R398.CardyMidTransfer
import KiwiLean.R398.PeelSquareSchwarz

/-!
# Diameter-free chart bounds on a shrunken disk

A logarithmic lift gives upper growth as well as a lower distance to
the exterior. The coarse exponent 1024 costs only a smaller power in
the choice of the shrinkage parameter.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

variable {V : Set Site}

theorem log_upper {f : ℂ → ℂ} {b z : ℂ} (L : Distortion.LogLift f b 0 1) (hz : ‖z‖ < 1) :
    dist (f z) b ≤ dist (f 0) b * (1-‖z‖) ^ (-(1024:ℝ)) := by
  have hz' : z ∈ ball (0:ℂ) 1 := by rwa [mem_ball,dist_zero_right]
  rw [dist_eq_norm,dist_eq_norm,← L.value _ hz',← L.value _ (mem_ball_self zero_lt_one),
    Complex.norm_exp,Complex.norm_exp,Real.rpow_def_of_pos (sub_pos.mpr hz),← Real.exp_add,
    Real.exp_le_exp]
  have cmp := (Complex.re_le_norm _).trans (L.change hz)
  rw [Complex.sub_re] at cmp
  linarith only [cmp]

variable (D : DiskMap V)

include D in
theorem origin_clearance : clearance V 0 ≤ 1024*radius V := by
  have cmp := D.upper_slope (D.clearance_pos D.origin) (clearance_ball V 0)
  rw [DiskMap.depth,D.back_zero,norm_zero,sub_zero,mul_one,D.deriv_project,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos D.pos,inv_mul_le_iff₀ D.pos] at cmp
  rwa [mul_comm] at cmp

theorem map_growth {z : ℂ} (hz : ‖z‖ < 1) :
    ‖D.map z‖ ≤ 2048 * radius V * (1-‖z‖)^(-(1024:ℝ)) := by
  obtain ⟨b,hb,eq⟩ := D.nearest_outside 0
  have le : dist 0 b ≤ 1024*radius V := eq ▸ origin_clearance D
  obtain ⟨L⟩ := Distortion.lift (b := b) zero_lt_one D.regular.1
    (D.left.injOn.mono ball_subset_closedBall)
    (fun w hw eq => hb (eq ▸ D.into hw))
  have cap := log_upper L hz
  rw [D.zero] at cap
  have p := sub_pos.mpr hz
  have one : 1 ≤ (1-‖z‖)^(-(1024:ℝ)) :=
    one_le_rpow_of_pos_of_le_one_of_nonpos p (sub_le_self _ (norm_nonneg _)) (by norm_num)
  have x := mul_le_mul_of_nonneg_right le (zero_le_one.trans one)
  have y := le_mul_of_one_le_right (dist_nonneg (x := (0:ℂ)) (y := b)) one
  rw [← dist_zero_right (D.map z)]
  have t := dist_triangle (D.map z) b 0
  rw [dist_comm b 0] at t
  linarith only [cap,x,y,t]

def core (δ : ℝ) : Set ℂ := {z | z ∈ tileRegion V ∧ δ/2 < D.depth z}

theorem core_open (δ : ℝ) : IsOpen (core D δ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have mem := (show IsOpen (tileRegion V) from isOpen_interior).mem_nhds hz.1
  have hc : ContinuousAt D.depth z :=
    continuousAt_const.sub (D.back.1.differentiableAt mem).continuousAt.norm
  exact inter_mem mem (hc.eventually (lt_mem_nhds hz.2))

theorem core_lower {δ : ℝ} (dp : 0 < δ) {z : ℂ} (hz : z ∈ core D δ) :
    radius V / 1024 * (δ/2)^(1024:ℝ) ≤ clearance V z :=
  (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hz.2.le (by norm_num))
    (div_nonneg D.pos.le (by norm_num))).trans (D.clearance_lower hz.1)

theorem core_upper {δ : ℝ} (dp : 0 < δ) {z : ℂ} (hz : z ∈ core D δ) :
    ‖z‖ ≤ 2048 * radius V * (δ/2)^(-(1024:ℝ)) := by
  have h := map_growth D (sub_pos.mp (D.depth_pos hz.1))
  rw [D.right (subset_closure hz.1)] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) hz.2.le (by norm_num))
    (mul_nonneg (by norm_num) D.pos.le))

theorem core_room {δ r : ℝ} (dp : 0 < δ) {z : ℂ} (hz : z ∈ tileRegion V)
    (deep : δ ≤ D.depth z) (small : 15*r ≤ clearance V z) :
    closedBall z r ⊆ core D δ := by
  intro y hy
  have cp := D.clearance_pos hz
  have ballIn := clearance_ball V z
  have near : dist y z ≤ clearance V z/15 := by linarith only [mem_closedBall.mp hy,small]
  have close := Banks.schwarz_close cp (D.back.1.mono ballIn) (D.onto.mono_left ballIn) near
  refine ⟨ballIn (mem_ball.mpr (by linarith only [cp,near])),?_⟩
  have diff := norm_sub_norm_le (D.project y) (D.project z)
  rw [← dist_eq_norm] at diff
  unfold DiskMap.depth at deep ⊢
  linarith only [close,diff,deep,dp]

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
