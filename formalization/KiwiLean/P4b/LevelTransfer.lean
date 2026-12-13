import KiwiLean.P4b.LevelOne
import KiwiLean.P4b.LampertiPrice

/-! Identification of the level-one power with the stationary exponent. -/
namespace KiwiLean.P4b
open Filter MeasureTheory Set Real Gauss
open scoped Topology

private theorem log_transfer {p q : ℝ → ℝ} {a D K d : ℝ}
    (hK : 0 < K) (hp : ∀ᶠ t in atTop, 0 < p t)
    (ht : Tendsto (fun t ↦ -log (p t) / t) atTop (𝓝 a))
    (hl : ∀ t, 0 ≤ t → K * p (t+d) ≤ q t)
    (hu : ∀ {t δ : ℝ}, 0 ≤ t → 0 < δ → δ < 1 → q t ≤ exp (D/δ) * p t ^ (1-δ)) :
    (∀ᶠ t in atTop, 0 < q t) ∧ Tendsto (fun t ↦ -log (q t) / t) atTop (𝓝 a) := by
  have hI : Tendsto (fun t : ℝ ↦ t) atTop atTop := tendsto_id
  have hd : Tendsto (fun t : ℝ ↦ t+d) atTop atTop := tendsto_id.atTop_add tendsto_const_nhds
  have hq : ∀ᶠ t in atTop, 0 < q t := by
    filter_upwards [hd.eventually hp,eventually_ge_atTop (0:ℝ)] with t h₁ h₂
    exact (mul_pos hK h₁).trans_le (hl t h₂)
  refine ⟨hq,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    have hh : Tendsto (fun δ : ℝ ↦ (1-δ)*a) (𝓝[>] 0) (𝓝 a) := by
      simpa [ContinuousWithinAt] using (show Continuous (fun δ : ℝ ↦ (1-δ)*a) by fun_prop).continuousWithinAt
        (s := Ioi 0) (x := 0)
    have hg : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ,hb',hδ,hδ'⟩ := ((hh.eventually (lt_mem_nhds hb)).and
      (hg.and (eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds zero_lt_one)))).exists
    have hh' : Tendsto (fun t ↦ -(D/δ)/t + (1-δ)*(-log (p t)/t)) atTop (𝓝 ((1-δ)*a)) := by
      simpa only [zero_add] using
        ((tendsto_const_nhds (x := -(D/δ))).div_atTop hI).add (ht.const_mul (1-δ))
    filter_upwards [hh'.eventually (lt_mem_nhds hb'),hp,hq,eventually_gt_atTop (0:ℝ)]
      with t hb₀ hp₀ hq₀ ht₀
    have he := log_le_log hq₀ (hu ht₀.le hδ hδ')
    rw [log_mul (exp_pos _).ne' (rpow_pos_of_pos hp₀ _).ne',log_exp,log_rpow hp₀] at he
    exact lt_of_lt_of_le hb₀ (by
      rw [← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right (by linarith) ht₀.le)
  · intro b hb
    have he : Tendsto (fun t : ℝ ↦ (t+d)/t) atTop (𝓝 1) := by
      have hh := (tendsto_const_nhds (x := (1:ℝ))).add
        ((tendsto_const_nhds (x := d)).div_atTop hI)
      rw [add_zero] at hh
      refine hh.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
      rw [add_div,div_self ht'.ne']
    have hh : Tendsto (fun t ↦ -log K/t + (-log (p (t+d))/(t+d))*((t+d)/t)) atTop (𝓝 a) := by
      simpa only [Function.comp_def,zero_add,mul_one] using
        ((tendsto_const_nhds (x := -log K)).div_atTop hI).add ((ht.comp hd).mul he)
    filter_upwards [hh.eventually (gt_mem_nhds hb),hd.eventually hp,
      eventually_gt_atTop (0:ℝ),hd.eventually (eventually_gt_atTop (0:ℝ))]
      with t hb₀ hp₀ ht₀ hd₀
    have hx := log_le_log (mul_pos hK hp₀) (hl t ht₀.le)
    rw [log_mul hK.ne' hp₀.ne'] at hx
    refine lt_of_le_of_lt ?_ hb₀
    change 0 < t+d at hd₀
    rw [← mul_div_assoc,div_mul_cancel₀ _ hd₀.ne',← add_div]
    exact div_le_div_of_nonneg_right (by linarith) ht₀.le

theorem LampertiLaw.Rescales.level_rate {h c r a : ℝ} {L : LampertiLaw h} {I : L.Ω → ℝ → ℝ}
    (hi : L.Rescales I c r) (hc : 0 < c) (hr : 0 < r)
    (hh : 0 < h) (hh' : h < 1) (ha : HasRate L.samples L.μ a) :
    HasLevelRate I L.μ a := by
  obtain ⟨K,d,hK,_,hl⟩ := hi.level_lower hc hh hh'
  obtain ⟨D,_,hu⟩ := L.tail_price hh hh' hc hr
  have hu' {T δ : ℝ} (ht : 0 ≤ T) (hd : 0 < δ) (hd' : δ < 1) :
      levelOne I L.μ (exp T) ≤ exp (D/δ) * survival L.samples L.μ T ^ (1-δ) := by
    rw [hi.level_eq hc]
    exact hu ht hd hd'
  obtain ⟨hp,he⟩ := log_transfer (q := fun t ↦ levelOne I L.μ (exp t)) hK ha.1 ha.2 hl hu'
  constructor
  · filter_upwards [tendsto_log_atTop.eventually hp,eventually_gt_atTop (0:ℝ)] with t ht ht'
    simpa only [exp_log ht'] using ht
  · refine (he.comp tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp only [Function.comp_apply,exp_log ht]

#print axioms LampertiLaw.Rescales.level_rate
end KiwiLean.P4b
