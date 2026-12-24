import KiwiLean.S0005.PlanarMoments

/-! # Brownian invariance under parabolic rescaling of the unit interval -/
noncomputable section
namespace KiwiLean.S0005
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ → Ω → ℂ}

def rescaled (W : ℝ → Ω → ℂ) (t s : ℝ) (ω : Ω) :=
  (Real.sqrt t:ℂ)⁻¹ * W (t*s) ω

private theorem scale_normal {t : ℝ} (ht : 0 < t) (u : ℝ) :
    HasLaw (fun z : ℂ => (Real.sqrt t:ℂ)⁻¹ * z) (planeNormal u) (planeNormal (t*u)) := by
  refine ⟨by fun_prop, ?_⟩
  rw [planeNormal,planeNormal,Measure.map_map (by fun_prop) (planeStep_meas _)]
  congr 1
  funext p
  simp only [Function.comp_apply,planeStep,Real.sqrt_mul ht.le,Complex.ofReal_mul]
  rw [mul_assoc,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne')]

theorem Brownian.rescale (h : Brownian μ W) {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) :
    Brownian μ (rescaled W t) := by
  have hb (s : ℝ) (hs : s ≤ 1) : t*s ≤ 1 := (mul_le_of_le_one_right ht.le hs).trans h1
  have hd (s u : ℝ) : rescaled W t u - rescaled W t s =
      (fun z : ℂ => (Real.sqrt t:ℂ)⁻¹ * z) ∘ (W (t*u) - W (t*s)) := by
    funext ω
    simp [rescaled,mul_sub]
  constructor
  · exact measurable_const.mul (h.measurable.comp
      ((measurable_const.mul measurable_fst).prodMk measurable_snd))
  · filter_upwards [h.continuous] with ω hω
    exact continuousOn_const.mul (hω.comp (f := fun s => t*s) (by fun_prop)
      (fun s hs => ⟨mul_nonneg ht.le hs.1,hb s hs.2⟩))
  · filter_upwards [h.start] with ω hω
    simp [rescaled,hω]
  · intro s u hs hsu hu
    let f (p : ℝ → ℂ) (r : ℝ) := (Real.sqrt t:ℂ)⁻¹ * p (t*r)
    have hm : Measurable f := by unfold f; fun_prop
    have he : history (rescaled W t) s = f ∘ history W (t*s) := by
      funext ω r
      simp only [history,rescaled,Function.comp_apply,f,
        mul_max_of_nonneg _ _ ht.le,mul_min_of_nonneg _ _ ht.le,mul_zero]
    rw [he,hd]
    exact (h.indep (mul_nonneg ht.le hs) (mul_lt_mul_of_pos_left hsu ht)
      (hb u hu)).comp hm (measurable_const.mul measurable_id)
  · intro s u hs hsu hu
    have hl := h.increment (mul_nonneg ht.le hs) (mul_lt_mul_of_pos_left hsu ht) (hb u hu)
    rw [← mul_sub] at hl
    rw [hd]
    exact (scale_normal ht _).comp hl

#print axioms Brownian.rescale
end KiwiLean.S0005
