module

public import KiwiLean.P16a.CriticalPoolScale

/-! Scale comparisons for a logarithmic deficit asymptotic to a fixed
positive multiple of the transition scale. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Real Asymptotics Topology
open Critical.Pool

private lemma log_deficit {L U : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hl : Tendsto L atTop atTop) (hu : Tendsto U atTop atTop)
    (h : Tendsto (fun n => U n / W (L n)) atTop (𝓝 c)) :
    Tendsto (fun n => log (U n) / log (L n)) atTop (𝓝 (1/2)) := by
  have hj := tendsto_log_atTop.comp hl
  have h₁ := (h.log hc.ne').div_atTop hj
  have h₂ := ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hj).const_add 1).div_const 2
  have ht := h₁.add h₂
  rw [add_zero,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [hl.eventually_gt_atTop 1,hu.eventually_gt_atTop 0] with n hl' hu'
  have hp := zero_lt_one.trans hl'
  have hj' := log_pos hl'
  dsimp only [Function.comp_apply,id_eq]
  rw [log_div hu'.ne' (w_pos hl').ne', W, log_sqrt (mul_pos hp hj').le, log_mul hp.ne' hj'.ne']
  field_simp
  ring

private lemma log_ratio_top : Tendsto (fun u : ℝ => u/log u) atTop atTop := by
  have h : Tendsto (fun u : ℝ => log u/u) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨isLittleO_log_id_atTop.tendsto_div_nhds_zero,?_⟩
    filter_upwards [eventually_gt_atTop 1] with u hu
    exact div_pos (log_pos hu) (zero_lt_one.trans hu)
  simpa only [Pi.inv_def,inv_div] using h.inv_tendsto_nhdsGT_zero

/-- Writing `L = log n` and `J = log L`, the transition hypothesis gives
`J ≪ U ≪ L` with both ratios tending to zero, and `U²/(L log U) → 2c²`. -/
theorem transition_scale {t : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hu : Tendsto (fun n : ℕ => log ((n:ℝ)/t n)/√(log n*log (log n))) atTop (𝓝 c)) :
    let U := fun n : ℕ => log ((n:ℝ)/t n)
    (fun n : ℕ => log (log n)) =o[atTop] U ∧
    U =o[atTop] (fun n : ℕ => log n) ∧
    (fun n : ℕ => log (log (log n))) =o[atTop] (fun n => log (U n)) ∧
    Tendsto (fun n => U n * (U n/log (U n)) / log n) atTop (𝓝 (2*c^2)) ∧
    Tendsto U atTop atTop ∧ Tendsto (fun n => U n/log (U n)) atTop atTop := by
  intro U
  let L (n : ℕ) := log n
  have hl : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hj := tendsto_log_atTop.comp hl
  change Tendsto (fun n => U n / W (L n)) atTop (𝓝 c) at hu
  have hs : Tendsto (fun n => L n / W (L n)) atTop atTop := scale_large.comp hl
  have hU : Tendsto U atTop atTop := by
    refine (hu.pos_mul_atTop hc (w_large.comp hl)).congr' ?_
    filter_upwards [hl.eventually_gt_atTop 1] with n hn
    exact div_mul_cancel₀ _ (w_pos hn).ne'
  have hu' := log_deficit hc hl hU hu
  have ht := tendsto_log_atTop.comp hU
  refine ⟨?_,?_,?_,?_,hU,log_ratio_top.comp hU⟩
  · apply (isLittleO_iff_tendsto' ?_).mpr
    · refine ((hu.inv₀ hc.ne').div_atTop hs).congr' ?_
      filter_upwards [hl.eventually_gt_atTop 1,hU.eventually_gt_atTop 0] with n hn hm
      have hp := zero_lt_one.trans hn
      have hw := w_pos hn
      have hq := log_pos hn
      change (U n / W (L n))⁻¹ / (L n / W (L n)) = log (L n) / U n
      rw [inv_div]
      field_simp
      rw [W,sq_sqrt (mul_pos hp hq).le]
    · filter_upwards [hU.eventually_gt_atTop 0] with n hn using fun h => (hn.ne' h).elim
  · apply (isLittleO_iff_tendsto' ?_).mpr
    · refine (hu.div_atTop hs).congr' ?_
      filter_upwards [hl.eventually_gt_atTop 1] with n hn
      exact div_div_div_cancel_right₀ (w_pos hn).ne' _ _
    · filter_upwards [hl.eventually_gt_atTop 0] with n hn using fun h => (hn.ne' h).elim
  · apply (isLittleO_iff_tendsto' ?_).mpr
    · have h := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hj).div hu'
        (by norm_num : (1:ℝ)/2 ≠ 0)
      rw [zero_div] at h
      refine h.congr' ?_
      filter_upwards [hl.eventually_gt_atTop 1] with n hn
      exact div_div_div_cancel_right₀ (log_pos hn).ne' _ _
    · filter_upwards [ht.eventually_gt_atTop 0] with n hn using fun h => (hn.ne' h).elim
  · have h := (hu.pow 2).div hu' (by norm_num : (1:ℝ)/2 ≠ 0)
    rw [show c^2 / (1/2) = 2*c^2 by ring] at h
    refine h.congr' ?_
    filter_upwards [hl.eventually_gt_atTop 1] with n hn
    have hp := zero_lt_one.trans hn
    have hq := log_pos hn
    change (U n / W (L n))^2 / (log (U n) / log (L n)) = U n * (U n/log (U n)) / L n
    rw [div_pow,W,sq_sqrt (mul_pos hp hq).le]
    field_simp

end KiwiLean.P16a
