import KiwiLean.R411.FractionalMultiplier
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The integrable multiplier and its inversion formula -/

namespace KiwiLean.R411

open Complex MeasureTheory Set Real Filter
open scoped Topology FourierTransform

/-- A constant estimate near zero and a power tail for both frequency rays. -/
theorem power_tail_estimate {f : ℝ → ℝ} (hm : Measurable f) (hn : ∀ v, 0 ≤ f v)
    {c A b : ℝ} (hc : 0 < c) (hb : b < -1)
    (h0 : ∀ v, f v ≤ A) (ht : ∀ v, c < |v| → f v ≤ |v| ^ b) :
    Integrable f ∧ (∫ v, f v) ≤ 2 * (c*A - c^(b+1)/(b+1)) := by
  have aux (g : ℝ → ℝ) (hg : Measurable g) (hp : ∀ v, 0 ≤ g v) (ha : ∀ v, g v ≤ A)
      (hq : ∀ v, c < v → g v ≤ v^b) :
      IntegrableOn g (Ioi 0) ∧ (∫ v in Ioi (0 : ℝ), g v) ≤ c*A - c^(b+1)/(b+1) := by
    have hl : IntegrableOn (fun _ => A) (Ioc 0 c) := integrableOn_const
      (by simp [Real.volume_Ioc])
    have hr := integrableOn_Ioi_rpow_of_lt hb hc
    have hgl : IntegrableOn g (Ioc 0 c) := hl.mono' hg.aestronglyMeasurable
      (Eventually.of_forall fun v => by rw [Real.norm_eq_abs, abs_of_nonneg (hp v)]; exact ha v)
    have hgr : IntegrableOn g (Ioi c) := by
      apply hr.mono' hg.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      rw [Real.norm_eq_abs, abs_of_nonneg (hp v)]
      exact hq v hv
    rw [← Ioc_union_Ioi_eq_Ioi hc.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi hgl hgr]
    refine ⟨hgl.union hgr, ?_⟩
    have h1 := setIntegral_mono_on hgl hl measurableSet_Ioc (fun v _ => ha v)
    have h2 := setIntegral_mono_on hgr hr measurableSet_Ioi hq
    rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hc.le, smul_eq_mul] at h1
    rw [integral_Ioi_rpow_of_lt hb hc] at h2
    rw [sub_eq_add_neg, ← neg_div]
    exact add_le_add h1 h2
  obtain ⟨hi, h1⟩ := aux f hm hn h0 (fun v hv => by
    simpa [abs_of_pos (hc.trans hv)] using ht v (by rwa [abs_of_pos (hc.trans hv)]))
  obtain ⟨hi', h2⟩ := aux (fun v => f (-v)) (by fun_prop) (fun v => hn _) (fun v => h0 _)
    (fun v hv => by
      simpa [abs_of_pos (hc.trans hv)] using ht (-v)
        (by rwa [abs_neg, abs_of_pos (hc.trans hv)]))
  have hl : IntegrableOn f (Iic 0) := by
    apply Iff.mpr integrableOn_Iic_iff_integrableOn_Iio
    simpa using (show IntegrableOn (fun v => f (-v)) (Ioi (-0)) by simpa using hi').comp_neg_Iio
  have hf : Integrable f := by simpa using hl.union hi
  rw [integral_comp_neg_Ioi, neg_zero] at h2
  rw [← integral_add_compl measurableSet_Ioi hf, compl_Ioi]
  exact ⟨hf, by rw [two_mul]; exact add_le_add h1 h2⟩

theorem fractionalMultiplier_norm (z v : ℝ) :
    ‖fractionalMultiplier z v‖ = ‖(z : ℂ) - I*v‖ ^ (-(3/2) : ℝ) := by
  simpa [fractionalMultiplier] using Complex.norm_cpow_real ((z : ℂ) - I*v) (-(3/2) : ℝ)

theorem fractionalMultiplier_bound {z : ℝ} (hz : 0 < z) (v : ℝ) :
    ‖fractionalMultiplier z v‖ ≤ z ^ (-(3/2) : ℝ) := by
  rw [fractionalMultiplier_norm]
  apply Real.rpow_le_rpow_of_nonpos hz _ (by norm_num)
  simpa [abs_of_pos hz] using Complex.abs_re_le_norm ((z : ℂ) - I*v)

theorem fractionalMultiplier_integrable {z : ℝ} (hz : 0 < z) :
    Integrable (fractionalMultiplier z) ∧
    (∫ v, ‖fractionalMultiplier z v‖) ≤ 2*π / √z := by
  have hm : Measurable (fractionalMultiplier z) := by unfold fractionalMultiplier; fun_prop
  have ht (v : ℝ) (hv : z < |v|) :
      ‖fractionalMultiplier z v‖ ≤ |v| ^ (-(3/2) : ℝ) := by
    rw [fractionalMultiplier_norm]
    apply Real.rpow_le_rpow_of_nonpos (hz.trans hv) _ (by norm_num)
    simpa using Complex.abs_im_le_norm ((z : ℂ) - I*v)
  obtain ⟨hi, he⟩ := power_tail_estimate hm.norm (fun _ => norm_nonneg _) hz
    (by norm_num : (-(3/2) : ℝ) < -1) (fractionalMultiplier_bound hz) ht
  refine ⟨(integrable_norm_iff hm.aestronglyMeasurable).mp hi, he.trans ?_⟩
  rw [show (-(3/2) : ℝ) + 1 = -(1/2) by norm_num,
    show (-(3/2) : ℝ) = -1 + -(1/2) by norm_num, Real.rpow_add hz, Real.rpow_neg hz.le,
    Real.rpow_neg hz.le, Real.rpow_one, ← Real.sqrt_eq_rpow]
  field_simp
  norm_num
  exact Real.pi_gt_three.le

theorem fractionalWeight_inversion {z : ℝ} (hz : 0 < z) (y : ℝ) :
    (fractionalWeight z y : ℂ) = ((2*π : ℝ)⁻¹ : ℝ) •
      ∫ v : ℝ, Complex.exp (-I * v * y) * fractionalMultiplier z v := by
  let w := fun x => (fractionalWeight z x : ℂ)
  have he : 𝓕 w = fun v => fractionalMultiplier z (-2*π*v) :=
    funext (fractionalWeight_fourier hz)
  have hpi : -2 * π ≠ 0 := by positivity
  have hw : Integrable (𝓕 w) := by
    rw [he]
    exact (integrable_comp_mul_left_iff _ hpi).mpr (fractionalMultiplier_integrable hz).1
  have hc : Continuous w := by unfold w fractionalWeight; fun_prop
  have hf := (fractionalWeight_integrable hz).fourierInv_fourier_eq hw (hc.continuousAt (x := y))
  have hs := Measure.integral_comp_mul_left
    (fun v : ℝ => Complex.exp (-I*v*y) * fractionalMultiplier z v) (-2*π)
  rw [abs_inv, neg_mul, abs_neg, abs_of_pos (by positivity : 0 < 2*π)] at hs
  rw [← hs, ← hf, Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with v
  rw [Real.inner_apply, smul_eq_mul, fractionalWeight_fourier hz, neg_mul]
  push_cast
  congr 2
  ring

#print axioms fractionalMultiplier_integrable
#print axioms fractionalWeight_inversion

end KiwiLean.R411
