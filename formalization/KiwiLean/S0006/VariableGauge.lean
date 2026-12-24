import KiwiLean.S0006.Gauge

/-! Deterministic gauge estimates useful for the fixed-dimensional and
proportional-dimensional companions. Unlike the 3/5 specialization, this
uses a freely varying positive parameter and a weighted axial-norm bound. -/
namespace KiwiLean.S0006

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def paramGauge (α : ℝ) (ell : E →ₗ[ℝ] ℝ) (x : E) : ℝ :=
  ‖x‖ - α*(ell x)^2/‖x‖

@[simp] theorem paramGauge_zero (α : ℝ) (ell : E →ₗ[ℝ] ℝ) : paramGauge α ell 0 = 0 := by
  simp [paramGauge]

theorem paramGauge_smul (α : ℝ) (ell : E →ₗ[ℝ] ℝ) (x : E) (t : ℝ) (ht : 0 ≤ t) :
    paramGauge α ell (t • x) = t*paramGauge α ell x := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hh : t = 0
  · simp [hh]
  have hn := norm_ne_zero_iff.mpr hx
  simp only [paramGauge, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, map_smul,smul_eq_mul]
  field_simp [hn,hh]

lemma paramGauge_nonneg (α : ℝ) (ell : E →ₗ[ℝ] ℝ) (hb : ∀ x, α*(ell x)^2 ≤ (1/2:ℝ)*‖x‖^2)
    (x : E) : 0 ≤ paramGauge α ell x := by
  by_cases hx : x = 0
  · simp [hx]
  unfold paramGauge
  apply sub_nonneg.mpr
  apply (div_le_iff₀ (norm_pos_iff.mpr hx)).2
  nlinarith [hb x,sq_nonneg ‖x‖]

/-- Sharp sufficient condition 2 α||ell||² ≤ 1. -/
theorem paramGauge_add_le (α : ℝ) (hα : 0 ≤ α) (ell : E →ₗ[ℝ] ℝ)
    (hbound : ∀ x, α*(ell x)^2 ≤ (1/2:ℝ)*‖x‖^2) (x y : E) :
    paramGauge α ell (x+y) ≤ paramGauge α ell x + paramGauge α ell y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  by_cases hxy : x+y = 0
  · simpa [hxy] using add_nonneg (paramGauge_nonneg α ell hbound x) (paramGauge_nonneg α ell hbound y)
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hd : 0 < ‖x+y‖ := norm_pos_iff.mpr hxy
  have hW : 0 < ‖x‖+‖y‖ := add_pos hr hs
  have htd : ‖x+y‖ ≤ ‖x‖+‖y‖ := norm_add_le _ _
  have hb := hbound ((‖x‖⁻¹ : ℝ) • x - (‖y‖⁻¹ : ℝ) • y)
  simp only [map_sub,map_smul,smul_eq_mul] at hb
  rw [← div_eq_inv_mul,← div_eq_inv_mul] at hb
  have hvar := variance_identity ‖x‖ ‖y‖ (ell x) (ell y) hr hs
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ ‖x‖*‖y‖/(‖x‖+‖y‖) by positivity)
  have hsimp : (‖x‖*‖y‖/(‖x‖+‖y‖)) * ((1/2 : ℝ)*
      ‖(‖x‖⁻¹ : ℝ) • x - (‖y‖⁻¹ : ℝ) • y‖^2) =
      (1/2 : ℝ)*(((‖x‖+‖y‖)^2-‖x+y‖^2)/(‖x‖+‖y‖)) := by
    rw [← scaled_diff_norm x y hx hy]; ring
  have hm' : α*(ell x^2/‖x‖+ell y^2/‖y‖-(ell x+ell y)^2/(‖x‖+‖y‖)) ≤
      (1/2:ℝ)*(((‖x‖+‖y‖)^2-‖x+y‖^2)/(‖x‖+‖y‖)) := by
    rw [hvar,← hsimp]
    convert hm using 1
    ring
  have hfact : ((‖x‖+‖y‖)^2-‖x+y‖^2)/(‖x‖+‖y‖) ≤ 2*(‖x‖+‖y‖-‖x+y‖) := by
    apply (div_le_iff₀ hW).2
    nlinarith [sq_nonneg (‖x‖+‖y‖-‖x+y‖)]
  have hquot : (ell x+ell y)^2/(‖x‖+‖y‖) ≤ (ell x+ell y)^2/‖x+y‖ :=
    div_le_div_of_nonneg_left (sq_nonneg _) hd htd
  have hquot' := mul_le_mul_of_nonneg_left hquot hα
  simp only [paramGauge,map_add,mul_div_assoc]
  linarith

theorem convex_param_section (α : ℝ) (hα : 0 ≤ α) (ell : E →ₗ[ℝ] ℝ)
    (hb : ∀ x, α*(ell x)^2 ≤ (1/2:ℝ)*‖x‖^2) :
    Convex ℝ {x : E | paramGauge α ell x ≤ 1} := by
  intro x hx y hy a b ha hb' hab
  change paramGauge α ell x ≤ 1 at hx
  change paramGauge α ell y ≤ 1 at hy
  change paramGauge α ell (a • x+b • y) ≤ 1
  calc
    _ ≤ paramGauge α ell (a • x)+paramGauge α ell (b • y) := paramGauge_add_le α hα ell hb _ _
    _ = _ := by rw [paramGauge_smul α ell x a ha,paramGauge_smul α ell y b hb']
    _ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb']

end KiwiLean.S0006
