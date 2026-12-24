import KiwiLean.R404.CutoffInversion

/-! # Replacing the exact clock by twice the normalized four-arm count

The error is uniform over all counts, including very large counts. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set MeasureTheory Filter GPSMarks GPSLocal ArmMenger GPSQuad Metric Snapshot
open scoped ENNReal NNReal Topology Classical

open Real

def factor (R : ℝ) := 2*R^(-(3/4:ℝ))

theorem factor_small : Tendsto factor atTop (𝓝 0) := by
  unfold factor
  simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/4)).const_mul (2:ℝ)

theorem rate_approx : ∀ᶠ R : ℝ in atTop,
    0 < factor R ∧ factor R ≤ rate R ∧ rate R ≤ factor R + 2 * factor R ^ 2 := by
  filter_upwards [factor_small.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    eventually_gt_atTop (0:ℝ)] with R small rp
  have pos : 0 < factor R := by unfold factor; positivity
  have room : 0 < 1-factor R := by linarith
  have eq : rate R = -log (1-factor R) := by
    change -log (1-min (1/2) (max 0 (factor R))) = _
    rw [max_eq_right pos.le,min_eq_right small.le]
  have low := Real.log_le_sub_one_of_pos room
  have high := Real.log_le_sub_one_of_pos (inv_pos.mpr room)
  rw [log_inv] at high
  have hi : (1-factor R)⁻¹ ≤ 1 + factor R + 2 * factor R ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ room]
    nlinarith only [mul_nonneg (sq_nonneg (factor R)) (sub_nonneg.mpr small.le)]
  rw [eq]
  exact ⟨pos,by linarith only [low],by linarith only [high,hi]⟩

theorem exp_approx {s x y : ℝ} (pos : 0 < x) (low : x ≤ s) (high : s ≤ x+2*x^2)
    (yp : 0 ≤ y) : exp (-x*y)-2*x ≤ exp (-s*y) ∧ exp (-s*y) ≤ exp (-x*y) := by
  refine ⟨?_,exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg low) yp)⟩
  have h := Real.add_one_le_exp ((x-s)*y)
  have give := mul_le_mul_of_nonneg_left h (exp_pos (-x*y)).le
  rw [← exp_add,show -x*y+(x-s)*y = -s*y by ring] at give
  have price := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x*y)) (exp_pos (-x*y)).le
  rw [← exp_add,show -x*y+x*y = 0 by ring,exp_zero] at price
  have a : exp (-x*y) * (x*y) ≤ 1 := by linarith only [price,exp_pos (-x*y)]
  apply le_trans _ give
  linarith only [mul_le_mul_of_nonneg_left a pos.le,
    mul_le_mul_of_nonneg_left high (mul_nonneg (exp_pos (-x*y)).le yp)]

theorem count_meas (r n : ℕ) (D : Finset Site) : Measurable (countCells r n D) := by
  unfold countCells candidates pool
  simp only [Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun j _ =>
    Measurable.ite (important_meas j n) measurable_const measurable_const

theorem mask_meas (B : Finset Site) (r : ℕ) : Measurable (mask r B) := by
  apply Measurable.of_eval
  intro i
  by_cases h : cell r i ∈ B
  · simp [mask,h]
  simpa [mask,h] using (measurable_pi_apply (X:=fun _ : Site => Bool) i)

theorem transform_int (r n : ℕ) (B D : Finset Site) {E : Set Config} (me : MeasurableSet E)
    {s : ℝ} (sp : 0 ≤ s) :
    Integrable (fun w => maskValue r B w E (exp (-s*(countCells r n D w:ℝ)))) (siteLaw half) := by
  refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 (Eventually.of_forall fun w => ?_)
  · exact Measurable.ite (mask_meas _ _ me)
      ((measurable_const.mul ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (count_meas r n D))).exp) measurable_const
  dsimp only [maskValue]
  split
  · rw [norm_of_nonneg (exp_pos _).le,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr sp) (Nat.cast_nonneg _)
  simp

theorem transform_approx {R : ℝ} (h : 0 < factor R ∧ factor R ≤ rate R ∧
    rate R ≤ factor R + 2 * factor R ^ 2) (r n : ℕ) (B D : Finset Site) {E : Set Config}
    (me : MeasurableSet E) :
    transform r n B D E (factor R) - 2*factor R ≤ transform r n B D E (rate R) ∧
    transform r n B D E (rate R) ≤ transform r n B D E (factor R) := by
  have left := transform_int r n B D me h.1.le
  have right := transform_int r n B D me (rate_nonneg R)
  have price (w : Config) := exp_approx h.1 h.2.1 h.2.2 (Nat.cast_nonneg (α:=ℝ) (countCells r n D w))
  unfold transform
  constructor
  · have cst : (∫ _w, 2*factor R ∂siteLaw half) = 2*factor R := by simp
    rw [← cst,← integral_sub left (integrable_const _)]
    refine integral_mono (left.sub (integrable_const _)) right fun w => ?_
    dsimp only [Pi.sub_apply,maskValue]
    split
    · exact (price w).1
    linarith only [h.1]
  refine integral_mono right left fun w => ?_
  dsimp only [maskValue]
  split
  · exact (price w).2
  exact le_rfl

#print axioms transform_approx
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
