import KiwiLean.P6b.EntropyCoercivity

/-! Quadratic expansion of x log x along a moving positive reference
point. This permits perturbing class sizes by order sqrt(n). -/
namespace KiwiLean.P6b.Spread
open Filter
open scoped Topology
noncomputable section

private theorem log_scaled_ge {U r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ U) :
    s-r ≤ U * (Real.log s - Real.log r) := by
  have hs' := hr.trans_le hrs
  have h := Real.log_le_sub_one_of_pos (div_pos hr hs')
  rw [Real.log_div hr.ne' hs'.ne'] at h
  have hh : (s-r)/s ≤ Real.log s - Real.log r := by
    rw [sub_div,div_self hs'.ne']
    linarith
  refine ((div_le_iff₀ hs').mp hh).trans ?_
  rw [mul_comm U]
  exact mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr (Real.log_le_log hr hrs))

theorem xlog_tangent_lower {U x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxU : x ≤ U) (hyU : y ≤ U) :
    y*Real.log y + (Real.log y+1)*(x-y) + (x-y)^2/(2*U) ≤ x*Real.log x := by
  have hU := hx.trans_le hxU
  let f (z : ℝ) := 2*U*(z*Real.log z)-z^2
  let d (z : ℝ) := 2*U*(Real.log z+1)-2*z
  have hder (z : ℝ) (hz : 0 < z) : HasDerivAt f (d z) z := by
    have hid : HasDerivAt (fun w : ℝ ↦ w) 1 z := hasDerivAt_id z
    have hm : HasDerivAt (fun w : ℝ ↦ w*Real.log w) (Real.log z+1) z := by
      refine (hid.mul (Real.hasDerivAt_log hz.ne')).congr_deriv ?_
      simp [hz.ne']
    refine ((hm.const_mul (2*U)).sub (hid.pow 2)).congr_deriv ?_
    simp [d]
  have hinc {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ U) : d r ≤ d s := by
    unfold d
    linarith only [log_scaled_ge hr hrs hs]
  have hmvt {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
      ∃ z, r < z ∧ z < s ∧ f s-f r = d z*(s-r) := by
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f d hrs
      (fun z hz ↦ (hder z (hr.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hder z (hr.trans hz.1))
    exact ⟨z,hz.1,hz.2,((eq_div_iff (sub_ne_zero.mpr hrs.ne')).mp he).symm⟩
  have he : d y*(x-y) ≤ f x-f y := by
    rcases lt_trichotomy x y with hxy|hxy|hxy
    · obtain ⟨z,hz,hzy,he⟩ := hmvt hx hxy
      have hh := mul_le_mul_of_nonneg_right (hinc (hx.trans hz) hzy.le hyU)
        (sub_nonneg.mpr hxy.le)
      linarith only [he,hh]
    · rw [hxy]
      simp
    · obtain ⟨z,hz,hzx,he⟩ := hmvt hy hxy
      rw [he]
      exact mul_le_mul_of_nonneg_right (hinc hy hz.le (hzx.le.trans hxU)) (sub_nonneg.mpr hxy.le)
  unfold f d at he
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith only [he]

variable {n X y : ℕ → ℝ} {a u : ℝ}

theorem mass_limit (hn : Tendsto n atTop atTop)
    (hy : Tendsto y atTop (𝓝 a))
    (hu : Tendsto (fun i ↦ (X i-n i*y i)/Real.sqrt (n i)) atTop (𝓝 u)) :
    Tendsto (fun i ↦ X i/n i) atTop (𝓝 a) := by
  have hh := (hu.div_atTop (Real.tendsto_sqrt_atTop.comp hn)).add hy
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply,div_div,← sq,Real.sq_sqrt hi.le,sub_div,
    mul_div_cancel_left₀ _ hi.ne',sub_add_cancel]

def residual (n X y : ℝ) : ℝ :=
  n * (X/n * Real.log (X/n) - (y*Real.log y + (Real.log y+1)*(X/n-y)))

theorem residual_limit (hn : Tendsto n atTop atTop)
    (hy : Tendsto y atTop (𝓝 a)) (ha : 0 < a)
    (hu : Tendsto (fun i ↦ (X i-n i*y i)/Real.sqrt (n i)) atTop (𝓝 u)) :
    Tendsto (fun i ↦ residual (n i) (X i) (y i)) atTop (𝓝 (u^2/(2*a))) := by
  have hx := mass_limit hn hy hu
  have hmin := hx.min hy
  have hmax := hx.max hy
  rw [min_self] at hmin
  rw [max_self] at hmax
  have hne : 2*a ≠ 0 := by positivity
  have hlo := (hu.pow 2).div (hmax.const_mul 2) hne
  have hhi := (hu.pow 2).div (hmin.const_mul 2) hne
  have he (m z v : ℝ) (hm : 0 < m) :
      ((z-m*v)/Real.sqrt m)^2 = m*(z/m-v)^2 := by
    rw [div_pow,Real.sq_sqrt hm.le]
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hn.eventually (eventually_gt_atTop 0),hx.eventually_const_lt ha,
      hy.eventually_const_lt ha] with i hi hx' hy'
    have h := xlog_tangent_lower hx' hy' (le_max_left _ _) (le_max_right _ _)
    simp only [Pi.div_apply]
    rw [he _ _ _ hi,mul_div_assoc,residual]
    exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr h) hi.le
  · filter_upwards [hn.eventually (eventually_gt_atTop 0),hmin.eventually_const_lt ha]
      with i hi hp
    have h := xlog_tangent_upper hp (min_le_left _ _) (min_le_right _ _)
    simp only [Pi.div_apply]
    rw [he _ _ _ hi,mul_div_assoc,residual]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr h) hi.le

#print axioms residual_limit
end
end KiwiLean.P6b.Spread
