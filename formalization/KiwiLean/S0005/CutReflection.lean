import KiwiLean.S0005.CutCoordinates
import KiwiLean.S0005.CutWindows

/-! S0005. Comparison of two reflected Gaussian terminal windows.
After crossing the barrier, the more distant window has less mass.
Before any step, the excess for the preferred window is at least
linear in the barrier distance. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

open scoped NNReal

abbrev target := Icc (3:ℝ) 4
def mirror (a : ℝ) : Set ℝ := (fun z => -2*a-z) ⁻¹' target

theorem mirror_meas (a : ℝ) : MeasurableSet (mirror a) :=
  (measurable_const.sub measurable_id) measurableSet_Icc

def coeff := 6 * gaussianPDFReal 0 1 6

theorem coeff_pos : 0 < coeff :=
  mul_pos (by norm_num) (gaussianPDFReal_pos _ _ _ one_ne_zero)

theorem real_law (s : ℝ) (hs : 0 ≤ s) :
    MeasurePreserving Complex.re (planeNormal s) (gaussianReal 0 ⟨s,hs⟩) := by
  refine ⟨by fun_prop,?_⟩
  have E : Complex.re ∘ planeStep s = (fun x => Real.sqrt s*x) ∘ Prod.fst := by
    funext p
    simp [planeStep]
  have F : MeasurePreserving Prod.fst normalPair (gaussianReal 0 1) := measurePreserving_fst
  rw [planeNormal,Measure.map_map (by fun_prop) (planeStep_meas s),E,
    ←Measure.map_map (by fun_prop) measurable_fst,F.map_eq,gaussianReal_map_const_mul,mul_zero,
    mul_one]
  simp [Real.sq_sqrt hs]
  rfl

private theorem gauss_real (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal m v).real target = ∫ x in target, gaussianPDFReal m v x := by
  rw [Measure.real,gaussianReal_apply_eq_integral _ hv,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]

theorem mirror_mass (a m : ℝ) (v : ℝ≥0) :
    gaussianReal m v (mirror a) = gaussianReal (-2*a-m) v target := by
  have hm : Measurable (fun x : ℝ => -2*a-x) := by fun_prop
  rw [mirror,←Measure.map_apply hm measurableSet_Icc,gaussianReal_map_const_sub]

theorem compare_hit {a y : ℝ} (ha : 0 ≤ a) (hy : y ≤ -a) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal y v target ≤ gaussianReal y v (mirror a) := by
  rw [mirror_mass,← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  change (gaussianReal _ _).real _ ≤ (gaussianReal _ _).real _
  rw [gauss_real _ hv,gauss_real _ hv]
  refine integral_mono_ae (integrable_gaussianPDFReal _ _).restrict
    (integrable_gaussianPDFReal _ _).restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  unfold gaussianPDFReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg (show 0 ≤ x+a by linarith [hx.1]) (show 0 ≤ -a-y by linarith)]

theorem normal_gap {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    coeff*a ≤ (gaussianReal 0 1).real target - (gaussianReal 0 1).real (mirror a) := by
  have em : (gaussianReal 0 1).real (mirror a) = (gaussianReal (-2*a) 1).real target := by
    simp only [Measure.real,mirror_mass,sub_zero]
  rw [em,gauss_real _ one_ne_zero,gauss_real _ one_ne_zero,←integral_sub
    (integrable_gaussianPDFReal _ _).restrict (integrable_gaussianPDFReal _ _).restrict]
  have E : coeff*a = ∫ _ in target, coeff*a := by
    simp [target,Real.volume_real_Icc]
    norm_num
  conv_lhs => rw [E]
  apply integral_mono_ae (integrable_const _) ((integrable_gaussianPDFReal _ _).restrict.sub
    (integrable_gaussianPDFReal _ _).restrict)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have K : gaussianPDFReal 0 1 6 ≤ gaussianPDFReal (-2*a) 1 x := by
    simp only [gaussianPDFReal,NNReal.coe_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [hx.1,hx.2]
  let r := 2*a*x + 2*a^2
  have H : gaussianPDFReal 0 1 x = gaussianPDFReal (-2*a) 1 x * Real.exp r := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_assoc,←Real.exp_add]
    unfold r
    ring_nf
  have L : 6*a ≤ Real.exp r - 1 :=
    (show 6*a ≤ r by unfold r; nlinarith [hx.1,sq_nonneg a]).trans
      (by linarith [Real.add_one_le_exp r])
  rw [Pi.sub_apply,H,←mul_sub_one]
  exact (show coeff*a = gaussianPDFReal 0 1 6 * (6*a) by unfold coeff; ring).le.trans
    (mul_le_mul K L (by positivity) (gaussianPDFReal_nonneg ..))

#print axioms normal_gap
end KiwiLean.S0005.Cut
