import KiwiLean.R404.RingRoughFixedSharp
import KiwiLean.R404.RingBiLipschitzCore
import KiwiLean.R404.RingBufferedImages

/-! A common physical radius works at every point of the trimmed chart.
In particular it controls the inverse images of actual lattice sites
even if initially their membership in the comparison board is unknown. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Set Filter MeasureTheory Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.RingTransfer

def panelMargin (d : ℝ) := d/8/(2/coreDepth (1-d/2))/4

theorem panel_margin_pos {d : ℝ} (dp : 0 < d) : 0 < panelMargin d := by
  have pos : 0 < 1-(1-d/2) := by linarith
  unfold panelMargin coreDepth
  positivity

theorem panel_inverse {V : Set Site} (D : DiskMap V) {d N : ℝ} (dp : 0 < d)
    (np : 0 < N) (size : N ≤ radius V) {z : ℂ} (small : ‖z‖ ≤ 1-d)
    {x : Site} (near : dist (center x/(N:ℂ)) (D.map z/(N:ℂ)) < 2*panelMargin d) :
    x ∈ V ∧ dist (D.project (center x)) z ≤ d/8 := by
  let r := 1-d/2
  have r1 : r < 1 := by unfold r; linarith
  have room : closedBall z (d/8) ⊆ closedBall (0:ℂ) r := by
    exact closedBall_subset_closedBall' (by rw [dist_zero_right]; unfold r; linarith)
  have cp : 0 < coreDepth r := div_pos (Real.rpow_pos_of_pos (sub_pos.mpr r1) _) (by norm_num)
  have localBall := inverse_buffer (show 0 < d/8 by positivity)
    (show 0 < 2/coreDepth r by positivity) (D.regular.1.div_const (radius V:ℂ))
    (room.trans (closedBall_subset_ball r1)) (by
      intro y hy
      have low := normalized_lower D r1 (small.trans (by unfold r;linarith))
        (mem_closedBall_zero_iff.mp (room hy))
      rw [div_mul_eq_mul_div,le_div_iff₀ cp]
      exact low)
  have close : center x/(radius V:ℂ) ∈ ball (D.map z/(radius V:ℂ)) (d/8/(2/coreDepth r)/2) := by
    rw [mem_ball,dist_eq_norm,← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos D.pos]
    rw [dist_eq_norm,← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos np] at near
    refine (div_le_div_of_nonneg_left (norm_nonneg _) np size).trans_lt (near.trans_eq ?_)
    unfold panelMargin r
    ring
  obtain ⟨y,hy,eq⟩ := localBall close
  have nz : (radius V:ℂ) ≠ 0 := by exact_mod_cast D.pos.ne'
  have fix : D.map y = center x := (div_left_inj' nz).mp eq
  have inside := closedBall_subset_ball r1 (room hy)
  have yes : center x ∈ tileRegion V := fix ▸ D.into inside
  refine ⟨of_not_not fun out => tile_outside out (center_tile _) yes,?_⟩
  rw [← fix,D.left (ball_subset_closedBall inside)]
  exact mem_closedBall.mp hy

theorem panel_in_box {V : Set Site} (D : Pointed V) (z : Triple) {N d : ℝ} (q : ℝ)
    (dp : 0 < d) (np : 0 < N) (size : radius V ≤ 2*N) :
    inBox (2*coreBound (1-d)) N (chartPanel D z d q) := by
  intro i x hx
  have base : x ∈ V ∩ {y | ‖D.relative (center y)‖ < 1-d} := by
    fin_cases i
    · exact hx
    · exact hx.1
    exact hx.1
  have sm : ‖D.project (center x)‖ < 1-d := by
    simpa only [mem_ofPred_eq,Pointed.relative,norm_mul,norm_inv,D.unit,inv_one,one_mul] using base.2
  have bound := normalized_bound D.toDiskMap (show 1-d < 1 by linarith) sm.le
  unfold normalizedMap at bound
  rw [D.right (subset_closure (Banks.center_in base.1)),norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos D.pos,div_le_iff₀ D.pos] at bound
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos np,div_le_iff₀ np]
  have nn : 0 ≤ coreBound (1-d) := by
    unfold coreBound
    have low : 0 < 1-(1-d) := by linarith
    positivity
  linarith only [bound,mul_le_mul_of_nonneg_left size nn]

#print axioms panel_inverse
#print axioms panel_in_box
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
