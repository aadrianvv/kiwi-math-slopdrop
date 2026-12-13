module

public import KiwiLean.P16a.TransitionScale

/-! Logarithmic cost of the alteration at a fixed point of the transition. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Real Asymptotics Topology

private lemma alteration_margin {c K : ℝ} (hc : 1/√2 < c)
    (hk : 0 < K) (hk' : K*(2*√2*c-2*c^2) < 1) :
    ∃ ε : ℝ, 0 < ε ∧ 1/√2+ε < c ∧ K*(√2-c+4*ε)*(2*c) < 1 := by
  have hc₀ : 0 < c := (by positivity : 0 < 1/√2).trans hc
  obtain ⟨ε,he,he'⟩ := exists_between (lt_min (sub_pos.mpr hc)
    (div_pos (sub_pos.mpr hk') (by positivity : 0 < 8*K*c)))
  have he'' := (lt_div_iff₀ (by positivity : 0 < 8*K*c)).mp (lt_min_iff.mp he').2
  exact ⟨ε,he,by linarith only [(lt_min_iff.mp he').1],by linarith only [he'']⟩

private lemma alteration_limits {L W U : ℕ → ℝ} {c K b z : ℝ}
    (hc : 0 < c) (hb : b < c) (hz : 2*b < c+z) (hk : K*z*(2*c) < 1)
    (hl : Tendsto L atTop atTop) (hw : Tendsto W atTop atTop)
    (hU : Tendsto U atTop atTop)
    (hu : Tendsto (fun n => U n / W n) atTop (𝓝 c))
    (hsmall : Tendsto (fun n => U n / L n) atTop (𝓝 0))
    (hh : Tendsto (fun n => U n * (U n/log (U n)) / L n) atTop (𝓝 (2*c^2))) :
    ∀ᶠ n in atTop,
      let H := U n/log (U n)
      b*W n+U n < L n ∧ log 4 + b*W n < U n ∧
      2*(b*W n) + log 8 + K*H*log 2 < U n + z*W n ∧
      K*H + (K*H+1)*(z*W n) + U n < L n := by
  let H (n : ℕ) := U n/log (U n)
  have hwL : Tendsto (fun n => W n / L n) atTop (𝓝 0) := by
    have h := hsmall.div hu hc.ne'
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [hU.eventually_gt_atTop 0] with n hn
    change U n/L n / (U n/W n) = W n/L n
    field_simp
  have hhW : Tendsto (fun n => H n / W n) atTop (𝓝 0) := by
    refine (hu.div_atTop (tendsto_log_atTop.comp hU)).congr (fun n => ?_)
    exact div_right_comm _ _ _
  have hhWL : Tendsto (fun n => H n * W n / L n) atTop (𝓝 (2*c)) := by
    have h := hh.div hu hc.ne'
    rw [show 2*c^2/c = 2*c by field_simp] at h
    refine h.congr' ?_
    filter_upwards [hU.eventually_gt_atTop 0] with n hn
    change U n * H n / L n / (U n / W n) = _
    field_simp
  have hhL : Tendsto (fun n => H n / L n) atTop (𝓝 0) := by
    refine (hhWL.div_atTop hw).congr' ?_
    filter_upwards [hw.eventually_gt_atTop 0] with n hn
    rw [div_right_comm,mul_div_cancel_right₀ _ hn.ne']
  have h₁ := (hwL.const_mul b).add hsmall
  have h₂ := ((tendsto_const_nhds (x := log 4)).div_atTop hw).add_const b
  have h₃ := (((tendsto_const_nhds (x := log 8)).div_atTop hw).const_add (2*b)).add
    (hhW.const_mul (K*log 2))
  have h₄ := (((hhL.const_mul K).add (hhWL.const_mul (K*z))).add (hwL.const_mul z)).add hsmall
  simp only [mul_zero,add_zero,zero_add] at h₁ h₂ h₃ h₄
  filter_upwards [hl.eventually_gt_atTop 0,hw.eventually_gt_atTop 0,
    h₁.eventually_lt_const zero_lt_one,h₂.eventually_lt hu hb,
    h₃.eventually_lt (hu.add_const z) hz,h₄.eventually_lt_const hk]
    with n hn hw' h₁' h₂' h₃' h₄'
  refine ⟨?_,?_,?_,?_⟩
  · rw [← mul_div_assoc,← add_div,div_lt_one hn] at h₁'
    exact h₁'
  · have hm := mul_lt_mul_of_pos_right h₂' hw'
    simpa only [add_mul,div_mul_cancel₀ _ hw'.ne'] using hm
  · have hm := mul_lt_mul_of_pos_right h₃' hw'
    simp only [add_mul,mul_assoc,div_mul_cancel₀ _ hw'.ne'] at hm
    change 2*(b*W n) + log 8 + K*H n*log 2 < U n + z*W n
    linarith only [hm]
  · have hm := mul_lt_mul_of_pos_right h₄' hn
    simp only [add_mul,mul_assoc,div_mul_cancel₀ _ hn.ne'] at hm
    change K*H n + (K*H n+1)*(z*W n) + U n < L n
    linarith only [hm]

/-- For fixed c and a strict lower coefficient K, the pool exponent and
the charge exponent admit a common positive margin. -/
theorem alteration_cost {t : ℕ → ℕ} {c K : ℝ} (hc : 1/√2 < c) (hc' : c < √2)
    (hk : 0 < K) (hk' : K*(2*√2*c-2*c^2) < 1)
    (ht : ∀ᶠ n in atTop, 1 ≤ t n ∧ t n ≤ n)
    (hu : Tendsto (fun n : ℕ => log ((n:ℝ)/t n)/√(log n*log (log n))) atTop (𝓝 c)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      let W := √(log n*log (log n))
      let U := log ((n:ℝ)/t n)
      let S := ⌊K*(U/log U)⌋₊
      let B := (1/√2+ε)*W
      let Z := (√2-c+4*ε)*W
      0 ≤ Z ∧ B ≤ log (t n) ∧ log 4 + log (t n) + B ≤ log n ∧
        2*B + log 8 + S*log 2 ≤ U+Z ∧ log ((S:ℝ)+1) + ((S:ℝ)+1)*Z < log (t n) := by
  obtain ⟨ε,he,hb,hkz⟩ := alteration_margin hc hk hk'
  have hc₀ : 0 < c := (by positivity : 0 < 1/√2).trans hc
  have heq : 2*(1/√2) = √2 := by
    rw [← mul_div_assoc, mul_one,div_eq_iff (by positivity),← sq,sq_sqrt (by norm_num)]
  have hz : 2*(1/√2+ε) < c+(√2-c+4*ε) := by linarith
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hW := Critical.Pool.w_large.comp hL
  obtain ⟨_,hsmall,_,hh,hU,_⟩ := transition_scale hc₀ hu
  have hcost := alteration_limits hc₀ hb hz hkz hL hW hU hu
    hsmall.tendsto_div_nhds_zero hh
  refine ⟨ε,he,?_⟩
  filter_upwards [ht,hcost,hU.eventually_gt_atTop 1,eventually_gt_atTop 0]
    with n ht' hh hu' hn W U S B Z
  change 1 < U at hu'
  change B + U < log n ∧ log 4 + B < U ∧
    2*B + log 8 + K*(U/log U)*log 2 < U+Z ∧
    K*(U/log U) + (K*(U/log U)+1)*Z + U < log n at hh
  have hz' : 0 ≤ Z := mul_nonneg (by linarith only [he,hc']) (sqrt_nonneg _)
  have he' : U = log n - log (t n) :=
    log_div (by positivity) (Nat.cast_pos.mpr ht'.1).ne'
  have hs : (S:ℝ) ≤ K*(U/log U) := Nat.floor_le
    (mul_nonneg hk.le (div_nonneg (by linarith) (log_pos hu').le))
  refine ⟨hz',by linarith only [he',hh.1],by linarith only [he',hh.2.1],?_,?_⟩
  · linarith only [hh.2.2.1,mul_le_mul_of_nonneg_right hs
      (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  · have hl := log_le_sub_one_of_pos (by positivity : 0 < (S:ℝ)+1)
    linarith only [hh.2.2.2,hl,he',hs,mul_le_mul_of_nonneg_right hs hz']

end KiwiLean.P16a
