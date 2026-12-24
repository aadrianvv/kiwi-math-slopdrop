import Mathlib

/-! A one-dimensional Gaussian density comparison for the conditional
affine dilation of the scalar coordinate. Only the displacement between
the output and its preimage is used; there is no ambient determinant. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
noncomputable section

variable {a b T s : ℝ} {c v : ℝ≥0}

private theorem exponent_clip (ha : 1 ≤ a) (hv : 0 < v) (_hs : 0 ≤ s)
    (hc : s*T^2 ≤ (v:ℝ)*(1-(c:ℝ))) {x : ℝ}
    (hx : |x| ≤ T) (hy : |a*x-x+b| ≤ s*T) :
    (c:ℝ) * exp (-(x-b)^2 / (2*(a^2*(v:ℝ)))) ≤ exp (-x^2 / (2*(v:ℝ))) := by
  have ha' : 0 < a := by linarith
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  let y := (x-b)/a
  have hd : |x-y| ≤ s*T := by
    have he : x-y = (a*x-x+b)/a := by unfold y; field_simp; ring
    rw [he,abs_div,abs_of_pos ha']
    exact (div_le_self (abs_nonneg _) ha).trans hy
  have ht := (abs_nonneg x).trans hx
  have hz : x*(x-y) ≤ s*T^2 := by
    calc
      _ ≤ |x*(x-y)| := le_abs_self _
      _ = |x| * |x-y| := abs_mul _ _
      _ ≤ T*(s*T) := mul_le_mul hx hd (abs_nonneg _) ht
      _ = _ := by ring
  have hp : (c:ℝ)-1 + -(x-b)^2/(2*(a^2*(v:ℝ))) ≤ -x^2/(2*(v:ℝ)) := by
    rw [show -(x-b)^2/(2*(a^2*(v:ℝ))) = -y^2/(2*(v:ℝ)) by unfold y; field_simp]
    field_simp
    nlinarith only [hz.trans hc,sq_nonneg (x-y)]
  have he : (c:ℝ) ≤ exp ((c:ℝ)-1) := by linarith only [add_one_le_exp ((c:ℝ)-1)]
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact exp_le_exp.mpr hp

theorem scalar_clip (ha : 1 ≤ a) (hv : 0 < v) (hs : 0 ≤ s)
    (hc : s*T^2 ≤ (v:ℝ)*(1-(c:ℝ))) {A : Set ℝ} (hA : MeasurableSet A)
    (hxy : ∀ x ∈ A, |x| ≤ T ∧ |a*x-x+b| ≤ s*T) :
    (c:ℝ≥0∞) * ((gaussianReal 0 v).map (fun t ↦ a*t+b)) A ≤ gaussianReal 0 v A := by
  have ha' : 0 < a := by linarith
  let w : ℝ≥0 := ⟨a^2,sq_nonneg _⟩ * v
  have hw : (w:ℝ) = a^2*(v:ℝ) := rfl
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have hw' : 0 < (w:ℝ) := by rw [hw]; positivity
  have hw₀ : 0 < w := by exact_mod_cast hw'
  have he : (gaussianReal 0 v).map (fun t ↦ a*t+b) = gaussianReal b w := by
    change (gaussianReal 0 v).map ((· + b) ∘ (a * ·)) = _
    rw [← Measure.map_map (by fun_prop : Measurable (fun x : ℝ ↦ x + b)) (by fun_prop),
      gaussianReal_map_const_mul,gaussianReal_map_add_const,mul_zero,zero_add]
    rfl
  rw [he,gaussianReal_apply _ hw₀.ne',gaussianReal_apply _ hv.ne',
    ← lintegral_const_mul _ (measurable_gaussianPDF _ _)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hA] with x hx
  obtain ⟨h₁,h₂⟩ := hxy x hx
  have hr : (√(2*π*(w:ℝ)))⁻¹ ≤ (√(2*π*(v:ℝ)))⁻¹ := by
    rw [← one_div,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (by rw [hw]; nlinarith only [mul_nonneg (show 0 ≤ a^2-1 by nlinarith) hv'.le])
      (by positivity))
  change (c:ℝ≥0∞) * ENNReal.ofReal (gaussianPDFReal b w x) ≤ ENNReal.ofReal (gaussianPDFReal 0 v x)
  rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [gaussianPDFReal,gaussianPDFReal,sub_zero,mul_left_comm]
  refine mul_le_mul hr ?_ (by positivity) (by positivity)
  rw [hw]
  exact exponent_clip ha hv hs hc h₁ h₂

#print axioms scalar_clip
end
end KiwiLean.P5d
