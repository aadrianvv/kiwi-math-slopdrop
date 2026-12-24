import KiwiLean.P4b.ComplementForcing

/-! Strict comparison of complementary Lamperti covariances. We apply
(D+1+a)(D+2-a) by first-order comparison, avoiding any interchange
of derivatives and infinite sums. -/
namespace KiwiLean.P4b
open Real Set
noncomputable section

private theorem integrating_factor {f g : ℝ → ℝ} (s : ℝ) (hf : Continuous f)
    (h0 : f 0 = 0) (hd : ∀ t, 0 < t → HasDerivAt f (g t - s*f t) t)
    (hg : ∀ t, 0 < t → 0 ≤ g t) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ f u := by
  let F (t : ℝ) := mode s t * f t
  have he (t : ℝ) (ht : t ∈ interior (Ici (0:ℝ))) :
      HasDerivAt F (mode s t * g t) t := by
    rw [interior_Ici] at ht
    refine ((dmode s t).mul (hd t ht)).congr_deriv ?_
    ring
  have hc : Continuous F := by unfold F mode; fun_prop
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) hc.continuousOn
    (fun t ht ↦ (he t ht).differentiableAt.differentiableWithinAt) (fun t ht ↦ by
      rw [(he t ht).deriv]
      rw [interior_Ici] at ht
      exact mul_nonneg (mode_pos _ _).le (hg t ht))
  have h := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
  simp only [F, h0, mul_zero] at h
  exact nonneg_of_mul_nonneg_right h (mode_pos _ _)

private def first (a t : ℝ) : ℝ :=
  K (1-a) t - K a t + (2*a-1) * R (1-a) t -
    lead a * (mode (-a) t - mode (-(1+a)) t)

private def second (a t : ℝ) : ℝ :=
  R (1-a) t - R a t - lead a * (mode (-a) t - (1+t)*mode (-(1+a)) t)

variable {a t : ℝ}

set_option maxHeartbeats 600000 in
private theorem first_nonneg (ha : 0 < a) (ha' : a < 1/2) (ht : 0 ≤ t) :
    0 ≤ first a t := by
  have hb : 0 < 1-a := by linarith
  refine integrating_factor (f := first a) (g := fun r ↦
    forcing (1-a) r - forcing a r -
      lead a * ((2-2*a)*mode (-a) r + (2*a-1)*mode (-(1+a)) r)) (2-a) ?_ ?_ ?_
      (fun r hr ↦ sub_nonneg.mpr (forcing_compare ha ha' hr)) ht
  · have h₁ := K_continuous hb
    have h₂ := K_continuous ha
    have h₃ := R_continuous hb
    unfold first mode
    fun_prop
  · unfold first
    rw [K_zero hb, K_zero ha, R_zero hb, mode_zero, mode_zero]
    ring
  intro r hr
  refine ((((dK hb hr).sub (dK ha hr)).add ((dR hb hr).const_mul (2*a-1))).sub
    (((dmode (-a) r).sub (dmode (-(1+a)) r)).const_mul (lead a))).congr_deriv ?_
  unfold first
  ring

private theorem second_nonneg (ha : 0 < a) (ha' : a < 1/2) (ht : 0 ≤ t) :
    0 ≤ second a t := by
  have hb : 0 < 1-a := by linarith
  refine integrating_factor (f := second a) (g := first a) (1+a) ?_ ?_ ?_
    (fun _ hr ↦ first_nonneg ha ha' hr.le) ht
  · have h₁ := R_continuous hb
    have h₂ := R_continuous ha
    unfold second mode
    fun_prop
  · unfold second
    rw [R_zero hb, R_zero ha, mode_zero, mode_zero]
    ring
  intro r hr
  have h := ((hasDerivAt_id' r).const_add 1).mul (dmode (-(1+a)) r)
  refine (((dR hb hr).sub (dR ha hr)).sub
    (((dmode (-a) r).sub h).const_mul (lead a))).congr_deriv ?_
  unfold second first
  ring

theorem complementary_sharp (ha : 0 < a) (ha' : a < 1/2) (ht : 0 ≤ t) :
    lead a * exp (-a*t) * (1-(1+t)*exp (-t)) ≤ R (1-a) t - R a t := by
  have h := sub_nonneg.mp (second_nonneg ha ha' ht)
  refine le_trans (le_of_eq ?_) h
  rw [mode, mode, show -(1+a)*t = -a*t + -t by ring, exp_add]
  ring

/-- Equation (4) with explicit constant a(1−2a)/(10+20a). -/
theorem complementary (ha : 0 < a) (ha' : a < 1/2) (ht : 0 ≤ t) :
    lead a / 5 * min (t^2) 1 * exp (-a*t) ≤ R (1-a) t - R a t := by
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (shape_lower ht)
    (mul_nonneg (lead_pos ha ha').le (exp_pos (-a*t)).le)).trans (complementary_sharp ha ha' ht))
  ring

#print axioms complementary_sharp
#print axioms complementary
end
end KiwiLean.P4b
