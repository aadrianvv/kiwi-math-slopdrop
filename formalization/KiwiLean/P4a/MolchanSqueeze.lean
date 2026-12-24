import KiwiLean.P4a.MolchanDifference

/-! Identification of the persistence rate from two maximum-increment
bounds. The barrier L=T^(hδ) costs hδ powers and changes the time to
T^(1−δ); both losses vanish as δ decreases to zero. -/
namespace KiwiLean.P4a.Molchan
open Filter Real Set
open scoped Topology
noncomputable section

variable {p : ℝ → ℝ} {θ h c δ : ℝ}

theorem rate_lower (hh : 0 < h) (hh' : h < 1) (hc : 0 < c)
    (hpos : ∀ᶠ T in atTop, 0 < p T)
    (hlim : Tendsto (fun T ↦ -log (p T)/log T) atTop (𝓝 θ))
    (lower : ∀ T : ℝ, 1 < T → ∀ δ : ℝ, 0 < δ → δ < 1 →
      p T ^ (1+δ) ≤ exp (16/δ) * (c*(T^h-(T-1)^h)))
    (hd : 0 < δ) (hd' : δ < 1) : 1-h ≤ (1+δ)*θ := by
  let C := exp (16/δ)*(c*(2*h))
  have hC : 0 < C := by unfold C; positivity
  have ht := (hlim.const_mul (1+δ)).add (Real.tendsto_log_atTop.const_div_atTop (log C))
  rw [add_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [hpos,eventually_ge_atTop (2:ℝ)] with T hp hT
  have ht₁ : 1 < T := by linarith
  have ht₀ := zero_lt_one.trans ht₁
  have he : p T ^ (1+δ) ≤ C*T^(h-1) := by
    refine (lower T ht₁ δ hd hd').trans ?_
    unfold C
    rw [mul_assoc, mul_assoc c]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (difference hh hh' hT).2 hc.le)
      (exp_pos _).le
  have hm := Real.log_le_log (by positivity) he
  rw [Real.log_rpow hp,Real.log_mul hC.ne' (by positivity),Real.log_rpow ht₀] at hm
  rw [← mul_div_assoc,← add_div,le_div_iff₀ (Real.log_pos ht₁)]
  linarith

theorem rate_upper (hh : 0 < h) (hh' : h < 1) (hc : 0 < c)
    (hpos : ∀ᶠ T in atTop, 0 < p T)
    (hlim : Tendsto (fun T ↦ -log (p T)/log T) atTop (𝓝 θ))
    (upper : ∀ q : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 1 < T → ∀ L : ℝ, 1 ≤ L →
      c*(T^h-(T-1)^h) ≤ (2*L)*p (T/L^(1/h)) + D/L^q)
    (hd : 0 < δ) (hd' : δ < 1) : (1-δ)*θ ≤ 1-h+h*δ := by
  let C := c*h/4
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨q,hq⟩ := exists_nat_gt (1/(h*δ))
  have hq' := (div_lt_iff₀' (by positivity)).mp hq
  obtain ⟨D,hD,he⟩ := upper q
  have hp := sub_pos.mpr hd'
  have hu := tendsto_rpow_atTop hp
  have ht := ((hlim.comp hu).const_mul (1-δ)).add
    (Real.tendsto_log_atTop.const_div_atTop (log C))
  rw [add_zero] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [hu.eventually hpos,eventually_ge_atTop (2:ℝ),
    discard_tail hh hc hq'.le hD] with T ht' hT hb
  have ht₁ : 1 < T := by linarith
  have ht₀ := zero_lt_one.trans ht₁
  have he' := he T ht₁ (T^(h*δ)) (Real.one_le_rpow ht₁.le (mul_pos hh hd).le)
  rw [powered_clock hh ht₀] at he'
  have hg : C*T^(h-1) ≤ T^(h*δ)*p (T^(1-δ)) := by
    unfold C
    linarith only [he',hb,mul_le_mul_of_nonneg_left (difference hh hh' hT).1 hc.le]
  have hm := Real.log_le_log (by positivity) hg
  rw [Real.log_mul hC.ne' (by positivity),Real.log_mul (by positivity) ht'.ne',
    Real.log_rpow ht₀,Real.log_rpow ht₀] at hm
  change (1-δ)*(-log (p (T^(1-δ)))/log (T^(1-δ))) + log C/log T ≤ 1-h+h*δ
  rw [Real.log_rpow ht₀, ← mul_div_assoc, mul_div_mul_left _ _ hp.ne',
    ← add_div,div_le_iff₀ (Real.log_pos ht₁)]
  linarith

theorem squeeze (hh : 0 < h) (hh' : h < 1) (hc : 0 < c)
    (hpos : ∀ᶠ T in atTop, 0 < p T)
    (hlim : Tendsto (fun T ↦ -log (p T)/log T) atTop (𝓝 θ))
    (lower : ∀ T : ℝ, 1 < T → ∀ δ : ℝ, 0 < δ → δ < 1 →
      p T ^ (1+δ) ≤ exp (16/δ) * (c*(T^h-(T-1)^h)))
    (upper : ∀ q : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 1 < T → ∀ L : ℝ, 1 ≤ L →
      c*(T^h-(T-1)^h) ≤ (2*L)*p (T/L^(1/h)) + D/L^q) :
    θ = 1-h := by
  have ht : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have he : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  apply le_antisymm
  · have hl := (ht.const_sub 1).mul_const θ
    have hr := (ht.const_mul h).const_add (1-h)
    rw [sub_zero,one_mul] at hl
    rw [mul_zero,add_zero] at hr
    exact le_of_tendsto_of_tendsto hl hr (he.mono fun _ hδ ↦
      rate_upper hh hh' hc hpos hlim upper hδ.1 hδ.2)
  have hl := (ht.const_add 1).mul_const θ
  rw [add_zero,one_mul] at hl
  exact ge_of_tendsto hl (he.mono fun _ hδ ↦
    rate_lower hh hh' hc hpos hlim lower hδ.1 hδ.2)

#print axioms rate_lower
#print axioms rate_upper
#print axioms squeeze
end
end KiwiLean.P4a.Molchan
