import KiwiLean.R404.GuardZero
import KiwiLean.R404.Dec23GPSUniformClock

/-! # Exact signed clock at the negative snapshot

Choose the rate so that the time −1 marginal is exactly the
physical bias on all sufficiently fine meshes. The rate is
defined also at small or nonpositive radii. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set Filter Real GPSMarks
open scoped Topology

def rate (R : ℝ) := -log (1-min (1/2) (max 0 (2*R^(-(3/4:ℝ)))))

theorem rate_nonneg (R : ℝ) : 0 ≤ rate R := by
  apply neg_nonneg.mpr
  apply log_nonpos
  · linarith only [min_le_left (1/2:ℝ) (max 0 (2*R^(-(3/4:ℝ))))]
  exact sub_le_self _ (le_min (by norm_num) (le_max_left _ _))

theorem fine_rate : ∀ᶠ R : ℝ in atTop,
    rate R * R^(3/4:ℝ) ≤ 4 ∧ biasAt (rate R) (rate_nonneg R) (-1) = nearCriticalProbability (-1) R := by
  filter_upwards [eventually_gt_atTop (0:ℝ),nearCriticalProbability_eventually_eq (-1),
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/4)).eventually_lt_const
      (by norm_num : (0:ℝ) < 1/4)] with R rp bias sm
  let x := R^(-(3/4:ℝ))
  have xp : 0 < x := by unfold x;positivity
  have xh : x < 1/4 := sm
  have room : 0 < 1-2*x := by linarith
  have eq : rate R = -log (1-2*x) := by
    change -log (1-min (1/2) (max 0 (2*x))) = _
    rw [max_eq_right (by positivity),min_eq_right (by linarith)]
  constructor
  · have a := Real.log_le_sub_one_of_pos (inv_pos.mpr room)
    rw [log_inv,← eq] at a
    have low : (1-2*x)⁻¹ ≤ 4*x+1 := by
      rw [inv_le_iff_one_le_mul₀ room]
      nlinarith
    have upper : rate R ≤ 4*x := by linarith
    refine (mul_le_mul_of_nonneg_right upper (by positivity : 0 ≤ R^(3/4:ℝ))).trans_eq ?_
    unfold x
    rw [rpow_neg rp.le,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]
  apply Subtype.ext
  change rawBias (rate R) (-1) = _
  rw [bias,rawBias,ite_eq_left (by norm_num),eq,mul_neg_one,neg_neg,exp_log room]
  unfold x
  ring

#print axioms fine_rate
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
