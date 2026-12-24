import KiwiLean.P4e.Window

/-! The exact zero event and a single pointwise error estimate for its
conditional probability. No independence is needed in this deterministic step. -/
namespace KiwiLean.P4e
open Set ProbabilityTheory MeasureTheory
open scoped unitInterval
noncomputable section

/-- A zero in the final closed interval of length x. -/
def late_zero (x : ℝ) (f : Trajectory) : Prop :=
  ∃ t : I, 1-x ≤ (t:ℝ) ∧ f t = 0

namespace Window
variable (w : Window)

def anchor : Trajectory →L[ℝ] ℝ :=
  w.sigma⁻¹ • ContinuousMap.evalCLM ℝ w.initial

def step : Trajectory →L[ℝ] Trajectory :=
  w.scale⁻¹ • (w.glide.compCLM ℝ ℝ -
    (ContinuousMap.evalCLM ℝ w.initial).smulRight (1 : Trajectory))

theorem anchor_apply (f : Trajectory) : w.anchor f = (w.sigma)⁻¹ * f w.initial := rfl

theorem step_apply (f : Trajectory) (z : I) :
    w.step f z = w.scale⁻¹ * (f (w.glide z) - f w.initial) := by
  change w.scale⁻¹ * (f (w.glide z) - f w.initial * (1:ℝ)) = _
  rw [mul_one]

def invDenom : Trajectory :=
  ⟨fun z ↦ (w.denom z)⁻¹, w.denom.continuous.inv₀
    (fun z ↦ ne_of_gt (by linarith [w.denom_lower z]))⟩

def residual : Trajectory →L[ℝ] Trajectory :=
  (ContinuousLinearMap.mul ℝ Trajectory w.invDenom).comp
    (w.step - w.anchor.smulRight w.reg)

theorem residual_apply (f : Trajectory) (t : I) :
    w.residual f t = (w.denom t)⁻¹ * (w.step f t - w.anchor f * w.reg t) := rfl

theorem recover (f : Trajectory) (z : I) :
    w.denom z * (w.anchor f + w.scale * w.residual f z) = f (w.glide z) := by
  have hd : 0 < w.denom z := by linarith [w.denom_lower z]
  rw [residual_apply, mul_add, mul_left_comm (w.denom z) w.scale, mul_inv_cancel_left₀ hd.ne']
  change (w.sigma + w.scale * w.reg z) * w.anchor f + _ = _
  rw [anchor_apply,step_apply]
  have hs := w.sigma_pos
  have hu := w.scale_pos
  field_simp
  ring

theorem late_zero_iff (f : Trajectory) :
    late_zero w.x f ↔ ∃ z : I, w.anchor f + w.scale * w.residual f z = 0 := by
  have he (z : I) : f (w.glide z) = 0 ↔ w.anchor f + w.scale * w.residual f z = 0 := by
    have hd : 0 < w.denom z := by linarith [w.denom_lower z]
    rw [← recover, mul_eq_zero, or_iff_right hd.ne']
  constructor
  · rintro ⟨t,ht,ht'⟩
    let z : I := ⟨((t:ℝ)-(1-w.x))/w.x,div_nonneg (sub_nonneg.mpr ht) w.xpos.le,
      (div_le_one w.xpos).mpr (by linarith [t.2.2])⟩
    have hz : w.glide z = t := by
      apply Subtype.ext
      change 1-w.x + w.x*(((t:ℝ)-(1-w.x))/w.x) = (t:ℝ)
      rw [mul_div_cancel₀ _ w.xpos.ne']
      ring
    exact ⟨z,(he z).mp (hz.symm ▸ ht')⟩
  · rintro ⟨z,hz⟩
    exact ⟨w.glide z,w.initial_le z,(he z).mpr hz⟩

theorem residual_dist (f : Trajectory) :
    ‖w.residual f - w.step f‖ ≤ 8*w.rho * (‖w.step f‖ + |w.anchor f|) := by
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro t
  have hd : 0 < w.denom t := by linarith [w.denom_lower t]
  have hD : |w.step f t| ≤ ‖w.step f‖ := (w.step f).norm_coe_le_norm t
  have hp := w.rho_pos
  have hZ := abs_nonneg (w.anchor f)
  have he : w.residual f t - w.step f t =
      ((1-w.denom t) * w.step f t - w.anchor f * w.reg t) / w.denom t := by
    rw [residual_apply]
    field_simp
    ring
  change |w.residual f t - w.step f t| ≤ _
  rw [he,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul (w.denom_gap t) hD (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (w.reg_le t) hZ
  have h₃ := mul_le_mul_of_nonneg_left (w.denom_lower t)
    (show 0 ≤ 8*w.rho * (‖w.step f‖ + |w.anchor f|) by positivity)
  linarith [mul_nonneg hp.le hZ]

theorem residual_norm (f : Trajectory) :
    ‖w.residual f‖^2 ≤ 8*(‖w.step f‖^2 + (w.anchor f)^2) := by
  have h := (w.residual_dist f).trans <|
    mul_le_of_le_one_left (by positivity) (show 8*w.rho ≤ 1 by linarith [w.rho_le])
  have h' : ‖w.residual f‖ ≤ 2*‖w.step f‖ + |w.anchor f| := by
    linarith [norm_sub_norm_le (w.residual f) (w.step f)]
  have he := pow_le_pow_left₀ (norm_nonneg _) h' 2
  nlinarith [sq_abs (w.anchor f),sq_nonneg (2*‖w.step f‖ - |w.anchor f|),sq_nonneg (w.anchor f)]

theorem residual_error (f : Trajectory) :
    |sectionMass w.scale (w.residual f) - phi * w.scale * width (w.step f)| ≤
      32*phi*w.scale*w.rho * (1+‖w.step f‖^2+(w.anchor f)^2) := by
  let d := ‖w.step f‖
  let v := w.anchor f
  have hp := phi_pos
  have hu := w.scale_pos
  have hr := w.rho_pos
  have h₁ : 2*phi*w.scale^2 * ‖w.residual f‖^2 ≤
      2*phi*(w.rho*w.scale) * (8*(d^2+v^2)) := by
    apply mul_le_mul _ (w.residual_norm f) (sq_nonneg _) (by positivity)
    rw [pow_two]
    gcongr
    exact w.scale_le
  have h₂ : |width (w.residual f) - width (w.step f)| ≤ 2*(8*w.rho*(1+d^2+v^2)) := by
    refine (width_dist _ _).trans (mul_le_mul_of_nonneg_left ((w.residual_dist f).trans ?_)
      (by norm_num))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change d + |v| ≤ 1 + d^2 + v^2
    nlinarith [sq_nonneg (d-1),sq_nonneg (|v|-1),sq_abs v,sq_nonneg d,sq_nonneg v]
  refine (abs_sub_le _ (phi * w.scale * width (w.residual f)) _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos (mul_pos hp hu)]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_pos hp hu).le
  apply (add_le_add ((window_mass_error hu.le (w.residual f)).trans h₁) h₃).trans
  change _ ≤ 32*phi*w.scale*w.rho * (1+d^2+v^2)
  linarith [show 0 ≤ phi*w.scale*w.rho by positivity]

#print axioms late_zero_iff
#print axioms residual_error
end Window
end
end KiwiLean.P4e
