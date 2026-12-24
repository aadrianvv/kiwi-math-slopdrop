import KiwiLean.S0006.Sections
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The fixed-dimensional shallow cylinder in the physical Euclidean metric. -/
namespace KiwiLean.S0006
open Set Metric
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At height z the allowed transverse radius solves r²-r≤s z². -/
noncomputable def shallowBody (s : ℝ) (e : E) : Set E :=
  {x | |axial e x| ≤ 1 ∧ ‖transverse e x‖^2 - ‖transverse e x‖ - s*(axial e x)^2 ≤ 0}

theorem shallow_closed (s : ℝ) (e : E) : IsClosed (shallowBody s e) := by
  have ha : Continuous (fun x : E => axial e x) := continuous_const.inner continuous_id
  have ht : Continuous (fun x : E => ‖transverse e x‖) :=
    (continuous_id.sub (ha.smul continuous_const)).norm
  exact (isClosed_le ha.abs continuous_const).inter
    (isClosed_le (((ht.pow 2).sub ht).sub (continuous_const.mul (ha.pow 2))) continuous_const)

theorem shallow_symmetric (s : ℝ) (e x : E) : x ∈ shallowBody s e ↔ -x ∈ shallowBody s e := by
  simp only [shallowBody, mem_ofPred_eq, map_neg, norm_neg, neg_sq, abs_neg]

theorem shallow_ball_subset {s : ℝ} (hs : 0 ≤ s) (e : E) (he : ‖e‖ = 1) :
    closedBall (0:E) 1 ⊆ shallowBody s e := by
  intro x hx
  have hn : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
  have ha : |axial e x| ≤ ‖x‖ := by simpa [axial_apply,he] using abs_real_inner_le_norm e x
  have hq := norm_decompose e he x
  have ht : ‖transverse e x‖ ≤ 1 := by
    nlinarith [sq_nonneg (axial e x), norm_nonneg x, norm_nonneg (transverse e x),
      mul_self_le_mul_self (norm_nonneg x) hn]
  exact ⟨ha.trans hn, by nlinarith [mul_nonneg (norm_nonneg (transverse e x)) (sub_nonneg.mpr ht), mul_nonneg hs (sq_nonneg (axial e x))]⟩

theorem shallow_subset_outer {s : ℝ} (hs : s ≤ 1/4) (e : E) (he : ‖e‖ = 1) :
    shallowBody s e ⊆ closedBall (0:E) 2 := by
  intro x hx
  obtain ⟨ha,ht⟩ := hx
  have ha' : (axial e x)^2 ≤ 1 := by nlinarith [sq_abs (axial e x), mul_self_le_mul_self (abs_nonneg (axial e x)) ha]
  have hsq : s*(axial e x)^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (axial e x))]
  have hb : ‖transverse e x‖ ≤ 3/2 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (show (0:ℝ) ≤ ‖transverse e x‖ from norm_nonneg _)]
  rw [mem_closedBall,dist_zero_right]
  nlinarith [norm_decompose e he x,
    mul_self_le_mul_self (norm_nonneg (transverse e x)) hb, norm_nonneg x]

theorem shallow_compact [ProperSpace E] {s : ℝ} (hs : s ≤ 1/4) (e : E) (he : ‖e‖ = 1) :
    IsCompact (shallowBody s e) :=
  (isCompact_closedBall _ _).of_isClosed_subset (shallow_closed s e) (shallow_subset_outer hs e he)

end KiwiLean.S0006
