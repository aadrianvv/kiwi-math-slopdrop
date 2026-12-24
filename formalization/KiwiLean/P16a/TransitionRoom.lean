module

public import KiwiLean.P16a.TransitionScale

/-! Simultaneous size bounds for the transition construction. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Real Topology

/-- The gap above 2c² absorbs the loss of 2U in the logarithmic product
budget. The bounds for the initial blocks hold uniformly in z ≤ 2. -/
theorem transition_room {t : ℕ → ℕ} {c D K : ℝ} (hc : 0 < c)
    (hD : 2*c^2 < D) (hK : 4 < K)
    (hu : Tendsto (fun n : ℕ => log ((n:ℝ)/t n)/√(log n*log (log n))) atTop (𝓝 c))
    (s : ℕ) (H : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let L := log n
      let U := log ((n:ℝ)/t n)
      let h := U/log U
      1 ≤ L ∧ 1 < U ∧ 0 < h ∧ H ≤ h ∧ h*U ≤ D*(L-2*U) ∧
        ((⌈K*h⌉₊:ℕ):ℝ) ≤ 10*U ∧ exp (-U) ≤ 1/10 ∧ 19*L/20 ≤ L-2*U ∧
        ∀ z : ℝ, z ≤ 2 → s*z*U + z*U ≤ L/10 := by
  obtain ⟨_,hs,_,hr,hU,hh⟩ := transition_scale hc hu
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hm := hr.add (hs.tendsto_div_nhds_zero.const_mul (2*D))
  rw [mul_zero,add_zero] at hm
  have hb := hs.tendsto_div_nhds_zero.const_mul (20*(s:ℝ)+40)
  rw [mul_zero] at hb
  filter_upwards [hL.eventually_ge_atTop 1,hU.eventually_gt_atTop 1,hh.eventually_ge_atTop H,
    hm.eventually_le_const hD,hb.eventually_le_const zero_lt_one,
    (tendsto_log_atTop.comp hU).eventually_ge_atTop K,hU.eventually_ge_atTop (log 10)]
      with n hL' hU' hh' hm' hb' hk' hl' L U h
  change 1 ≤ L at hL'
  change 1 < U at hU'
  change U*h/L + 2*D*(U/L) ≤ D at hm'
  change (20*(s:ℝ)+40)*(U/L) ≤ 1 at hb'
  change K ≤ log U at hk'
  change log 10 ≤ U at hl'
  have hL₀ := zero_lt_one.trans_le hL'
  have hU₀ := zero_lt_one.trans hU'
  have hh₀ : 0 < h := div_pos hU₀ (log_pos hU')
  rw [← mul_div_assoc (2*D),← add_div,div_le_iff₀ hL₀] at hm'
  rw [← mul_div_assoc,div_le_one hL₀] at hb'
  refine ⟨hL',hU',hh₀,hh',by linarith only [hm'],?_,?_,?_,?_⟩
  · have hk₀ : 0 < K := by linarith only [hK]
    have hku : K*h ≤ U := by
      unfold h
      rw [← mul_div_assoc,div_le_iff₀ (log_pos hU'),mul_comm]
      exact mul_le_mul_of_nonneg_left hk' hU₀.le
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ K*h),hku,hU']
  · rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ((log_le_iff_le_exp (by norm_num)).mp hl')
  · linarith only [hb',mul_nonneg (Nat.cast_nonneg (α := ℝ) s) hU₀.le]
  intro z hz
  have hz' := mul_le_mul_of_nonneg_right hz hU₀.le
  linarith only [hb',hz',mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg s),hU₀]

end KiwiLean.P16a
