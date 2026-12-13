import KiwiLean.P4b.SmallLag

/-! Regular coordinates for both first derivatives at lag zero. -/
namespace KiwiLean.P4b
open Real Set Filter
open scoped Topology
noncomputable section

def logQuot (h t : ℝ) := part h t * log (part h t) / (2*h)
def varQuot (h t : ℝ) :=
  (4 * (CH h t + gapQuot h t) + (4+4*h)*SH h t - 2*SH (1+h) t +
    2 * sh (t/2)^2 * logQuot h t) / (2+4*h)
def speedQuot (h t : ℝ) :=
  ((4+4*h)*h*SH h t - 2*(1+h)*SH (1+h) t +
    (2+2*h)*cosh (t/2)*sh (t/2)*part h t) / (2+4*h)

variable {h t : ℝ}

theorem logQuot_continuous {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (fun z : ℝ × ℝ ↦ logQuot z.1 z.2) p :=
  (Real.continuous_mul_log.continuousAt.comp (part_continuous hp)).div
    (by fun_prop) (by positivity)

theorem varQuot_continuous {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (fun z : ℝ × ℝ ↦ varQuot z.1 z.2) p := by
  have h₁ := gap_continuous hp
  have h₂ := logQuot_continuous hp
  unfold varQuot CH SH
  fun_prop (disch := positivity)

theorem speedQuot_continuous {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (fun z : ℝ × ℝ ↦ speedQuot z.1 z.2) p := by
  have := part_continuous hp
  unfold speedQuot SH
  fun_prop (disch := positivity)

theorem varQuot_origin (hh : 0 < h) : varQuot h 0 = h := by
  unfold varQuot
  rw [gap_origin hh]
  simp [CH, SH, logQuot, part, pole, Real.zero_rpow (show 2*h ≠ 0 by positivity)]
  field_simp
  ring

theorem speedQuot_origin (hh : 0 < h) : speedQuot h 0 = h^2-1 := by
  simp [speedQuot, SH, part, pole, Real.zero_rpow (show 2*h ≠ 0 by positivity)]
  field_simp
  ring

theorem covar_mul (hh : 0 < h) (ht : 0 ≤ t) :
    (2+4*h)*R h t = (4+4*h)*cosh (h*t) - 2*cosh ((1+h)*t) + (pole t)^(2+2*h) := by
  rw [R_formula hh ht, mul_div_cancel₀ _ (by positivity)]
  rfl

set_option maxHeartbeats 600000 in
theorem variation_eq (hh : 0 < h) (ht : 0 < t) :
    variation h t = t^2 * varQuot h t := by
  have hx : 0 < pole t := mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by positivity))
  have hi := hasDerivAt_id' h
  have hl := ((hi.const_mul 4).const_add 2).mul (hurst_deriv hh ht.le)
  have hc := ((hi.const_mul 4).const_add 4).mul (hi.mul_const t).cosh
  have hs := (((hi.const_add 1).mul_const t).cosh).const_mul 2
  have hr := ((hi.const_mul 2).const_add 2).const_rpow hx
  have he : (fun z ↦ (2+4*z)*R z t) =ᶠ[𝓝 h]
      (fun z ↦ (4+4*z)*cosh (z*t) - 2*cosh ((1+z)*t) + (pole t)^(2+2*z)) := by
    filter_upwards [lt_mem_nhds hh] with z hz using covar_mul hz ht.le
  have hu := hl.unique (((hc.sub hs).add hr).congr_of_eventuallyEq he)
  have hg : logQuot h t = part h t * log (pole t) := by
    unfold logQuot part
    rw [Real.log_rpow hx]
    field_simp
  rw [power_id hh ht.le, sh_id, sh_id, ch_id] at hu
  unfold varQuot
  rw [hg, ← mul_div_assoc, eq_div_iff (by positivity)]
  linarith only [hu, gap_identity hh ht.le]

set_option maxHeartbeats 600000 in
theorem speed_eq (hh : 0 < h) (ht : 0 < t) :
    speed h t = t * speedQuot h t := by
  have hx : 0 < pole t := mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by positivity))
  have hi := hasDerivAt_id' t
  have hl := (dR hh ht).const_mul (2+4*h)
  have hc := ((hi.const_mul h).cosh).const_mul (4+4*h)
  have hs := ((hi.const_mul (1+h)).cosh).const_mul 2
  have hp : HasDerivAt pole (cosh (t/2)) t :=
    (((hi.div_const 2).sinh).const_mul 2).congr_deriv (by ring)
  have hr := hp.rpow_const (p := 2+2*h) (.inl hx.ne')
  have he : (fun z ↦ (2+4*h)*R h z) =ᶠ[𝓝 t]
      (fun z ↦ (4+4*h)*cosh (h*z) - 2*cosh ((1+h)*z) + (pole z)^(2+2*h)) := by
    filter_upwards [lt_mem_nhds ht] with z hz using covar_mul hh (le_of_lt hz)
  have hu := hl.unique (((hc.sub hs).add hr).congr_of_eventuallyEq he)
  rw [show 2+2*h-1 = 2*h+1 by ring, Real.rpow_add_one hx.ne', sh_id, sh_id] at hu
  unfold speedQuot speed part
  rw [← mul_div_assoc, eq_div_iff (by positivity)]
  rw [pole_id] at hu ⊢
  linarith only [hu]

#print axioms variation_eq
#print axioms speed_eq
#print axioms varQuot_continuous
#print axioms speedQuot_continuous
end
end KiwiLean.P4b
