import RadialPolynomialSlope
namespace KiwiLean.P3a
open Filter
open scoped BigOperators Topology

theorem radialPoint_pow (ζ : ℂ) (x : ℝ) {k : ℕ} (hk : k≠0) :
    radialPoint ζ x ^ k = radialPoint (ζ^k) (x-Real.log (k:ℝ)) := by
  rw [radialPoint, mul_pow, ← Complex.ofReal_pow,radialParameter_pow x hk, radialPoint]

/-- Dividing each translated log by its own radial parameter rather than
the common parameter changes the limiting sum by zero. -/
theorem tendsto_remove_radial_shift_denominator {J : Type*} [Fintype J]
    (f : J→ℝ→ℝ) (b : J→ℝ) (M r : ℝ) (_hM : 0≤M)
    (hf : ∀ i x, ‖f i x‖≤M)
    (h : Tendsto (fun x : ℝ => ∑ i, f i (x-b i) * ((x-b i)/x)) atTop (𝓝 r)) :
    Tendsto (fun x : ℝ => ∑ i, f i (x-b i)) atTop (𝓝 r) := by
  have ht (i : J) : Tendsto (fun x : ℝ => f i (x-b i)*(b i/x)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hc : Tendsto (fun x : ℝ => (M*|b i|)/x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hc
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have hx0 : 0≤x := by linarith
    rw [norm_mul, norm_div,Real.norm_eq_abs (b i),Real.norm_eq_abs x,abs_of_nonneg hx0,
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (hf i _) (div_nonneg (abs_nonneg _) hx0)
  have he := tendsto_finsetSum (Finset.univ : Finset J) (fun i _ => ht i)
  simp only [Finset.sum_const_zero] at he
  have hh := h.add he
  simp only [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add,← add_div,sub_add_cancel,div_self (by linarith : x≠0),mul_one]

/-- The clamped angular profile remains continuous and bounded over all
real parameter values, while agreeing with the logarithmic radial quotient
on the entire part of the ray used for the asymptotic equations. -/
noncomputable def clampedAngularLog (H : ℂ→ℂ) (ζ : ℂ) (T x : ℝ) : ℝ :=
  -Real.log ‖H (radialPoint ζ (max x T))‖ / max x T

theorem clampedAngularLog_continuous (H : ℂ→ℂ) {ζ : ℂ} (hζ : ‖ζ‖=1)
    {T : ℝ} (hT : 0<T)
    (han : ∀ z, ‖z‖<1 → AnalyticAt ℂ H z ∧ H z≠0) :
    Continuous (clampedAngularLog H ζ T) := by
  rw [continuous_iff_continuousAt]
  intro x
  have ht : ContinuousAt (fun t : ℝ => max t T) x :=
    (continuous_id.max continuous_const).continuousAt
  have hpC : Continuous (radialPoint ζ) :=
    (Complex.continuous_ofReal.comp radialParameter_continuous).mul continuous_const
  have hpoint : ContinuousAt (fun t => radialPoint ζ (max t T)) x :=
    hpC.continuousAt.comp ht
  have hp : ‖radialPoint ζ (max x T)‖<1 := (radialPoint_norm hζ _).trans_lt (radialParameter_lt_one _)
  have hc : ContinuousAt (fun t => H (radialPoint ζ (max t T))) x :=
    ContinuousAt.comp' (f:=fun t => radialPoint ζ (max t T)) (g:=H)
      (han (radialPoint ζ (max x T)) hp).1.continuousAt hpoint
  have hl : ContinuousAt (fun t => Real.log ‖H (radialPoint ζ (max t T))‖) x :=
    ContinuousAt.comp' (f:=fun t => ‖H (radialPoint ζ (max t T))‖) (g:=Real.log)
      (Real.continuousAt_log (norm_ne_zero_iff.mpr (han _ hp).2)) hc.norm
  exact hl.neg.div ht (hT.trans_le (le_max_right _ _)).ne'

theorem clampedAngularLog_bound (H : ℂ→ℂ) {ζ : ℂ} (hζ : ‖ζ‖=1) (r K L T : ℝ)
    (hT : 1≤T) (hR : ∀ x≥T,r≤radialParameter x) (hK : 0≤K) (hL : 0≤L)
    (hb : ∀ z, r≤‖z‖ → ‖z‖<1 → |Real.log ‖H z‖|≤K+L*Real.log ((1-‖z‖)⁻¹)) :
    ∀ x, ‖clampedAngularLog H ζ T x‖ ≤ K+L+L*Real.log 2 := by
  intro x
  let t := max x T
  have ht : 1≤t := hT.trans (le_max_right _ _)
  have hpos : 0<t := zero_lt_one.trans_le ht
  have htp : r≤radialParameter t := hR _ (le_max_right _ _)
  have Hb := hb (radialPoint ζ t) ((radialPoint_norm hζ t).symm ▸ htp)
    ((radialPoint_norm hζ t).symm ▸ radialParameter_lt_one t)
  rw [radialPoint_norm hζ t,Real.log_inv] at Hb
  have hl := (radial_log_gap_bounds t hpos.le).1
  have h2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hb' : |Real.log ‖H (radialPoint ζ t)‖| ≤ (K+L+L*Real.log 2)*t := by
    have H₁ := mul_le_mul_of_nonneg_left (show -Real.log (1-radialParameter t)≤t+Real.log 2 by linarith) hL
    have H₂ := mul_le_mul_of_nonneg_left (show 1≤t from ht) (show 0≤K+L*Real.log 2 by positivity)
    nlinarith
  rw [clampedAngularLog,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos hpos]
  exact (div_le_iff₀ hpos).mpr hb'

#print axioms clampedAngularLog_bound
#print axioms tendsto_remove_radial_shift_denominator
end KiwiLean.P3a
