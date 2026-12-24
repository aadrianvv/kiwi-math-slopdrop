import KiwiLean.R404.PivotalWindow
import KiwiLean.R404.PivotalCollision

/-! # Choosing the initial radius window

For all sufficiently large initial radii the angular cutoff remains
much wider than the chart mesh, and a positive lower barrier implies
the cutoff. This choice is uniform across a factor-two window. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem powers {x y a b : ℝ} (le : x < y) (bp : 0 < b) :
    ∀ᶠ R : ℝ in atTop, a * R^x ≤ b * R^y := by
  have sm : Tendsto (fun R : ℝ => a * R^(-(y-x))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr le)).const_mul a
  filter_upwards [eventually_gt_atTop (0:ℝ),sm.eventually_lt_const bp] with R rp ok
  rw [neg_sub,rpow_sub rp,← mul_div_assoc,div_lt_iff₀ (rpow_pos_of_pos rp _)] at ok
  exact ok.le

def aperture (N q : ℝ) := (2*N)^(-q)/32

structure Start (N q δ : ℝ) : Prop where
  one : 1 ≤ N
  large : 2 ≤ legRatio * N
  position : 0 < aperture N q
  tiny : aperture N q ≤ legRatio/16
  mesh : tileConstant * N^(-holder) ≤ aperture N q / 16
  size : ∀ R : ℝ, N ≤ R → R^(-δ)*factor δ ≤ 1
  gap : ∀ R : ℝ, N ≤ R → R^(-q) ≤ (R^(-δ)/2)^3

theorem eventually_start {q δ : ℝ} (dp : 0 < δ) (dq : 3*δ < q) (qh : q < holder) :
    ∀ᶠ N : ℝ in atTop, Start N q δ := by
  have qp : 0 < q := by linarith
  have b : 0 < (2:ℝ)^(-q)/32/16 := by positivity
  have lim : Tendsto (fun N : ℝ => aperture N q) atTop (𝓝 0) := by
    have decay := (tendsto_rpow_neg_atTop qp).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
    simpa [aperture,Function.comp_def] using decay.div_const 32
  have small : Tendsto (fun R : ℝ => R^(-δ)*factor δ) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_rpow_neg_atTop dp).mul_const (factor δ)
  obtain ⟨L,sl⟩ := eventually_atTop.mp (small.eventually_lt_const zero_lt_one)
  obtain ⟨K,gl⟩ := eventually_atTop.mp (powers (x := -q) (y := -δ*3) (a := 1)
    (by linarith) (by norm_num : (0:ℝ) < 1/8))
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2/legRatio),
    eventually_ge_atTop L,eventually_ge_atTop K,
    powers (a := tileConstant) (neg_lt_neg qh) b,
    lim.eventually_lt_const (div_pos legRatio_pos (by norm_num : (0:ℝ) < 16))]
    with N n1 large ls lg mes tiny
  have np := zero_lt_one.trans_le n1
  refine ⟨n1,?_,by unfold aperture;positivity,tiny.le,?_,fun R nr => (sl R (ls.trans nr)).le,?_⟩
  · rw [div_le_iff₀ legRatio_pos,mul_comm] at large
    exact large
  · rw [aperture,mul_rpow (by norm_num) np.le]
    exact mes.trans_eq (by ring)
  intro R nr
  have g := gl R (lg.trans nr)
  rw [one_mul,show -δ*3 = -δ*((3:ℕ):ℝ) by norm_num,rpow_mul_natCast (np.trans_le nr).le] at g
  exact g.trans_eq (by ring)

variable {N q δ : ℝ} {Q : Quad}

theorem Start.size_at (start : Start N q δ) (big : N ≤ radius Q.sites) :
    decay δ Q * factor δ ≤ 1 := by
  rw [decay_eq (zero_lt_one.trans_le (start.one.trans big))]
  exact start.size _ big

theorem Start.positive_separated (start : Start N q δ) (marked : MarkedQuad Q)
    (big : N ≤ radius Q.sites) (pos : 0 < barrier δ (-1) Q) : separated q Q := by
  apply positive_wide marked (start.size_at big) pos
  rw [one_div,inv_inv,decay_eq (radius_pos marked)]
  exact start.gap _ big

theorem Start.pinned (start : Start N q δ) (qp : 0 < q) (marked : MarkedQuad Q)
    (big : N ≤ radius Q.sites) (small : radius Q.sites ≤ 2*N)
    (pos : 0 < barrier δ (-1) Q) : pinCost (2*N) (aperture N q) ≤ price Q := by
  have np := zero_lt_one.trans_le start.one
  apply price_window marked small (start.large.trans (mul_le_mul_of_nonneg_left big legRatio_pos.le))
    start.position start.tiny
  · exact (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos np big (neg_nonpos.mpr holder_pos.le))
      tileConstant_pos.le).trans start.mesh
  apply positive_wide marked (start.size_at big) pos
  rw [one_div,inv_inv,aperture,mul_div_cancel₀ _ (by norm_num : (32:ℝ) ≠ 0),
    decay_eq (radius_pos marked)]
  exact (rpow_le_rpow_of_nonpos (radius_pos marked) small (neg_nonpos.mpr qp.le)).trans
    (start.gap _ big)

#print axioms eventually_start
#print axioms Start.pinned
end KiwiLean.R404.Triangular.PivotalAngle
