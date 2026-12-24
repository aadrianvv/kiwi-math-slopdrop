import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! S0006: the analytic hourglass's section convexity.  This uses a direct
weighted variance identity instead of the Hessian argument in the manuscript. -/
namespace KiwiLean.S0006

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def gauge (ell : E →ₗ[ℝ] ℝ) (x : E) : ℝ :=
  ‖x‖ - (3/5 : ℝ) * (ell x)^2 / ‖x‖

@[simp] theorem gauge_zero (ell : E →ₗ[ℝ] ℝ) : gauge ell 0 = 0 := by
  simp [gauge]

theorem gauge_smul (ell : E →ₗ[ℝ] ℝ) (x : E) (t : ℝ) (ht : 0 ≤ t) :
    gauge ell (t • x) = t * gauge ell x := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases h : t = 0
  · simp [h]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [gauge, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, map_smul,
    smul_eq_mul]
  field_simp [hn, h]

lemma variance_identity (r s a b : ℝ) (hr : 0 < r) (hs : 0 < s) :
    a^2 / r + b^2 / s - (a+b)^2 / (r+s) =
      (r*s/(r+s)) * (a/r-b/s)^2 := by
  field_simp [hr.ne', hs.ne', show r+s ≠ 0 by positivity]
  ring

lemma scaled_diff_norm (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    (‖x‖ * ‖y‖) * ‖(‖x‖⁻¹ : ℝ) • x - (‖y‖⁻¹ : ℝ) • y‖^2 =
    (‖x‖ + ‖y‖)^2 - ‖x+y‖^2 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [norm_sub_sq_real, norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
    real_inner_smul_left, real_inner_smul_right]
  field_simp [hr.ne', hs.ne']
  ring

theorem gauge_nonneg (ell : E →ₗ[ℝ] ℝ) (hbound : ∀ x, (ell x)^2 ≤ (5/6 : ℝ) * ‖x‖^2)
    (x : E) : 0 ≤ gauge ell x := by
  by_cases hx : x = 0
  · simp [hx]
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  unfold gauge
  apply sub_nonneg.mpr
  apply (div_le_iff₀ hr).2
  nlinarith [hbound x, sq_nonneg ‖x‖]

/-- The subadditivity threshold is exactly the manuscript's sufficient condition
on the squared axial projection.  It applies in every dimension. -/
theorem gauge_add_le (ell : E →ₗ[ℝ] ℝ)
    (hbound : ∀ x, (ell x)^2 ≤ (5/6 : ℝ) * ‖x‖^2) (x y : E) :
    gauge ell (x+y) ≤ gauge ell x + gauge ell y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  by_cases hxy : x+y = 0
  · simpa [hxy] using add_nonneg (gauge_nonneg ell hbound x) (gauge_nonneg ell hbound y)
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hd : 0 < ‖x+y‖ := norm_pos_iff.mpr hxy
  have hW : 0 < ‖x‖+‖y‖ := add_pos hr hs
  have htd : ‖x+y‖ ≤ ‖x‖+‖y‖ := norm_add_le _ _
  have hb := hbound ((‖x‖⁻¹ : ℝ) • x - (‖y‖⁻¹ : ℝ) • y)
  simp only [map_sub, map_smul, smul_eq_mul] at hb
  rw [← div_eq_inv_mul, ← div_eq_inv_mul] at hb
  have hvar := variance_identity ‖x‖ ‖y‖ (ell x) (ell y) hr hs
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ ‖x‖*‖y‖/(‖x‖+‖y‖) by positivity)
  have hsimp : (‖x‖*‖y‖/(‖x‖+‖y‖)) * ((5/6 : ℝ) *
      ‖(‖x‖⁻¹ : ℝ) • x - (‖y‖⁻¹ : ℝ) • y‖^2) =
      (5/6 : ℝ) * (((‖x‖+‖y‖)^2 - ‖x+y‖^2) / (‖x‖+‖y‖)) := by
    rw [← scaled_diff_norm x y hx hy]
    ring
  rw [← hvar, hsimp] at hm
  have hfact : ((‖x‖+‖y‖)^2 - ‖x+y‖^2) / (‖x‖+‖y‖) ≤ 2*(‖x‖+‖y‖-‖x+y‖) := by
    apply (div_le_iff₀ hW).2
    nlinarith [sq_nonneg (‖x‖+‖y‖-‖x+y‖)]
  have hquot : (ell x + ell y)^2 / (‖x‖+‖y‖) ≤ (ell x + ell y)^2 / ‖x+y‖ := by
    exact div_le_div_of_nonneg_left (sq_nonneg _) hd htd
  simp only [gauge, map_add, mul_div_assoc]
  linarith

/-- Any linear subspace on which the axial functional has squared norm at most
5/6 has a convex unit section of the hourglass gauge. -/
theorem convex_unit_section (ell : E →ₗ[ℝ] ℝ)
    (hbound : ∀ x, (ell x)^2 ≤ (5/6 : ℝ) * ‖x‖^2) :
    Convex ℝ {x : E | gauge ell x ≤ 1} := by
  intro x hx y hy a b ha hb hab
  change gauge ell x ≤ 1 at hx
  change gauge ell y ≤ 1 at hy
  change gauge ell (a • x + b • y) ≤ 1
  calc
    gauge ell (a • x + b • y) ≤ gauge ell (a • x) + gauge ell (b • y) :=
      gauge_add_le ell hbound _ _
    _ = a * gauge ell x + b * gauge ell y := by rw [gauge_smul ell x a ha, gauge_smul ell y b hb]
    _ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

end KiwiLean.S0006
