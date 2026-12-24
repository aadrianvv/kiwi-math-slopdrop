import KiwiLean.R398.PeelTransition

/-!
# One-sided motion at the endpoint without an integrability assumption

At the replacement endpoint there need not be positive separation
from the Herglotz measure. Work at radius r < 1 and pass only the sign
of the imaginary part to the boundary. This also covers a reset to
an all-white boundary.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

theorem radial_sign {r t b : ℝ} (rp : 0 ≤ r) (side : t+b ∈ Icc (0:ℝ) π) :
    (herglotzRieszKernel 0 (r*ray (-b)) (ray t)).im ≤ 0 := by
  have ht : ray t = ray (t+b)*ray (-b) := by
    rw [← ray_add,show t+b + -b=t by ring]
  have ne := norm_ne_zero_iff.mp ((ray_unit (-b)).trans_ne one_ne_zero)
  rw [herglotzRieszKernel_def,sub_zero,sub_zero,ht,← add_mul,← sub_mul,mul_div_mul_right _ _ ne,
    Complex.div_im,← sub_div]
  apply div_nonpos_of_nonpos_of_nonneg _ (Complex.normSq_nonneg _)
  have im : (ray (t+b)).im = sin (t+b) := by
    rw [ray_trig,Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_im,Complex.ofReal_re,zero_add,mul_one,mul_zero,add_zero]
  simp only [Complex.add_im,Complex.sub_im,Complex.add_re,Complex.sub_re,
    Complex.ofReal_re,Complex.ofReal_im,im,sub_zero,add_zero]
  linarith only [mul_nonneg rp (sin_nonneg_of_nonneg_of_le_pi side.1 side.2)]

namespace PositiveLog

variable {δ : ℝ} (L : PositiveLog δ)

theorem integrable_inside {w : ℂ} (hw : ‖w‖ < 1) :
    Integrable (fun t => herglotzRieszKernel 0 w (ray t)) L.measure := by
  apply Integrable.mono' (integrable_const (2/(1-‖w‖))) (measurable w).aestronglyMeasurable
  filter_upwards with t
  rw [herglotzRieszKernel_def,sub_zero,sub_zero,norm_div]
  exact div_le_div₀ (by norm_num)
    ((norm_add_le (ray t) w).trans (by linarith only [hw,ray_unit t])) (sub_pos.mpr hw)
    (by simpa only [ray_unit] using norm_sub_norm_le (ray t) w)

theorem inside_sign {r b : ℝ} (hr : r ∈ Ico (0:ℝ) 1)
    (side : ∀ᵐ t ∂L.measure, t+b ∈ Icc (0:ℝ) π) :
    (L.H (r*ray (-b))).im ≤ 0 := by
  have hw : ‖(r:ℂ)*ray (-b)‖ < 1 := by
    rw [norm_mul,ray_unit,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1]
    exact hr.2
  rw [← L.representation (by rwa [mem_ball,dist_zero_right]),← Complex.imCLM_apply,
    ← Complex.imCLM.integral_comp_comm (L.integrable_inside hw)]
  exact integral_nonpos_of_ae (side.mono fun _ ht => radial_sign hr.1 ht)

theorem endpoint_sign {b : ℝ} (side : ∀ᵐ t ∂L.measure, t+b ∈ Icc (0:ℝ) π) :
    (L.H (ray (-b))).im ≤ 0 := by
  let f : ℝ → ℂ := fun r => r*ray (-b)
  have maps : MapsTo f (Icc 0 1) (closure (ball (0:ℂ) 1)) := by
    intro r hr
    rw [closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right]
    change ‖(r:ℂ)*ray (-b)‖ ≤ 1
    rw [norm_mul,ray_unit,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1]
    exact hr.2
  have hc : ContinuousOn (fun r => (L.H (f r)).im) (Icc 0 1) :=
    Complex.continuous_im.comp_continuousOn (L.regular.2.comp
      (show Continuous f from by unfold f;fun_prop).continuousOn maps)
  have h := hc 1 ⟨zero_le_one,le_rfl⟩
  have he : Tendsto (fun r => (L.H (f r)).im) (𝓝[<] 1) (𝓝 (L.H (f 1)).im) :=
    h.tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ico_mem_nhdsLT zero_lt_one) Ico_subset_Icc_self)))
  have le := le_of_tendsto he ((eventually_mem_set.mpr
    (Ico_mem_nhdsLT zero_lt_one)).mono fun _ hr => L.inside_sign hr side)
  simpa only [f,Complex.ofReal_one,one_mul] using le

end PositiveLog
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
