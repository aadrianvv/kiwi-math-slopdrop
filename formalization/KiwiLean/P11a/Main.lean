import KiwiLean.P11a.UpperEndpoints
import KiwiLean.P11a.SecondLower

/-! The exact logarithmic powers in the two endpoint counts, and the
resulting nonexistence of a comparison function of the divisor interval. -/

namespace KiwiLean.P11a
open Filter Asymptotics
open scoped Topology

private theorem logPower_limit {j : ℕ} {u : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlo : ∀ᶠ z : ℕ in atTop, a * J z^j / L z ≤ u z)
    (hhi : ∀ᶠ z : ℕ in atTop, u z ≤ b * J z^j * Real.log (J z)^12 / L z) :
    Tendsto (fun z : ℕ => Real.log (L z * u z) / Real.log (J z)) atTop (𝓝 (j : ℝ)) := by
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.comp hL
  have hlog : Tendsto (fun z : ℕ => Real.log (J z)) atTop atTop :=
    Real.tendsto_log_atTop.comp hJ
  have hu := (Real.isLittleO_log_id_atTop.comp_tendsto hlog).tendsto_div_nhds_zero
  have hlu : Tendsto (fun z : ℕ => Real.log (Real.log (J z)) / Real.log (J z))
      atTop (𝓝 0) := hu
  have h1 : Tendsto (fun z : ℕ => (j : ℝ) + Real.log a / Real.log (J z))
      atTop (𝓝 (j : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (j : ℝ))).add (hlog.const_div_atTop (Real.log a))
  have h2 : Tendsto (fun z : ℕ => (j : ℝ) + Real.log b / Real.log (J z) +
      12 * (Real.log (Real.log (J z)) / Real.log (J z))) atTop (𝓝 (j : ℝ)) := by
    simpa using ((tendsto_const_nhds (x := (j : ℝ))).add (hlog.const_div_atTop (Real.log b))).add
      ((tendsto_const_nhds (x := (12 : ℝ))).mul hlu)
  have both : ∀ᶠ z : ℕ in atTop,
      (j : ℝ) + Real.log a / Real.log (J z) ≤ Real.log (L z * u z) / Real.log (J z) ∧
      Real.log (L z * u z) / Real.log (J z) ≤
        (j : ℝ) + Real.log b / Real.log (J z) +
        12 * (Real.log (Real.log (J z)) / Real.log (J z)) := by
    filter_upwards [hlo, hhi, hL.eventually (eventually_gt_atTop 0),
      hJ.eventually (eventually_gt_atTop 1)] with z hl hh hLz hJz
    have hj0 : 0 < J z := by linarith
    have hl0 := Real.log_pos hJz
    have Hlo : a * J z^j ≤ L z * u z := by
      simpa only [mul_comm (L z) (u z)] using (div_le_iff₀ hLz).mp hl
    have Hhi : L z * u z ≤ b * J z^j * Real.log (J z)^12 := by
      simpa only [mul_comm (L z) (u z)] using (le_div_iff₀ hLz).mp hh
    have Zlo : 0 < a * J z^j := by positivity
    have Z : 0 < L z * u z := Zlo.trans_le Hlo
    have hLo := Real.log_le_log Zlo Hlo
    have hHi := Real.log_le_log Z Hhi
    rw [Real.log_mul ha.ne' (pow_pos hj0 _).ne', Real.log_pow] at hLo
    rw [Real.log_mul (mul_pos hb (pow_pos hj0 _)).ne' (pow_pos hl0 _).ne',
      Real.log_mul hb.ne' (pow_pos hj0 _).ne', Real.log_pow, Real.log_pow] at hHi
    constructor
    · apply (le_div_iff₀ hl0).mpr
      calc
        _ = Real.log a + (j : ℝ) * Real.log (J z) := by field_simp; ring
        _ ≤ _ := hLo
    · apply (div_le_iff₀ hl0).mpr
      calc
        _ ≤ _ := hHi
        _ = _ := by push_cast; field_simp; ring
  exact h1.squeeze' h2 (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)

/-- The small endpoint has logarithmic power one. -/
theorem square_endpoint_log_power :
    Tendsto (fun z : ℕ => Real.log (L z * normalizedCount 2 z) / Real.log (J z))
      atTop (𝓝 (1 : ℝ)) := by
  obtain ⟨C,hC,h⟩ := firstEndpoint_upper
  have hlo : ∀ᶠ z : ℕ in atTop, (1 / 16384 : ℝ) * J z^1 / L z ≤ normalizedCount 2 z := by
    filter_upwards [firstEndpoint_lower] with z hz
    simpa only [pow_one, mul_comm (1 / 16384 : ℝ), mul_one_div, div_div] using hz
  simpa only [Nat.cast_one] using logPower_limit (by norm_num) hC hlo
    (by simpa only [pow_one] using h)

/-- The fourth-power endpoint has logarithmic power two. -/
theorem fourth_endpoint_log_power :
    Tendsto (fun z : ℕ => Real.log (L z * normalizedCount 4 z) / Real.log (J z))
      atTop (𝓝 (2 : ℝ)) := by
  obtain ⟨C,hC,h⟩ := secondEndpoint_upper
  let a := (Real.log (7 / 6) / 2)^2 / 1024
  have ha : 0 < a := by
    unfold a
    have hpos := Real.log_pos (by norm_num : (1 : ℝ) < 7 / 6)
    positivity
  have hlo : ∀ᶠ z : ℕ in atTop, a * J z^2 / L z ≤ normalizedCount 4 z := by
    filter_upwards [secondEndpoint_lower] with z hz
    convert hz using 1
    unfold a
    ring
  simpa only [Nat.cast_ofNat] using logPower_limit ha hC hlo h

/-- No function of the interval alone gives an order at the two cutoffs. -/
theorem no_common_order :
    ¬ ∃ (g : ℕ → ℕ → ℝ) (A B : ℝ), 0 < A ∧ 0 < B ∧
      (∀ᶠ z in atTop, A * g (cutoff z) z ≤ normalizedCount 2 z ∧
        normalizedCount 4 z ≤ B * g (cutoff z) z) := by
  obtain ⟨C,hC,h⟩ := firstEndpoint_upper
  let c := (Real.log (7 / 6) / 2)^2 / 1024
  have hc : 0 < c := by
    unfold c
    have hpos := Real.log_pos (by norm_num : (1 : ℝ) < 7 / 6)
    positivity
  have hLower : ∀ᶠ z : ℕ in atTop, c * J z^2 / L z ≤ normalizedCount 4 z := by
    filter_upwards [secondEndpoint_lower] with z hz
    convert hz using 1
    unfold c
    ring
  exact no_common_order_for_Count_of_bounds hC hc h hLower

/-- Even allowing an arbitrary interval function and any fixed lower
threshold on y cannot give a uniform comparison in Ford's range. -/
theorem no_uniform_order_in_ford_range :
    ¬ ∃ (g : ℕ → ℕ → ℝ) (A B : ℝ) (Y : ℕ), 0 < A ∧ 0 < B ∧
      ∀ x y z : ℕ, Y ≤ y → y ^ 10 ≤ z → z ^ 2 ≤ x →
        A * g y z ≤ ((counted 11 x y z).card : ℝ) / x ∧
          ((counted 11 x y z).card : ℝ) / x ≤ B * g y z := by
  rintro ⟨g,A,B,Y,hA,hB,h⟩
  apply no_common_order
  refine ⟨g,A,B,hA,hB,?_⟩
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.comp hL
  let T : ℝ := max (Y : ℝ) 1
  filter_upwards [upper_cutoff_admissible, eventually_gt_atTop (0 : ℕ),
    hJ.eventually (eventually_ge_atTop T)] with z hz hz0 hJz
  have hJ1 : 1 ≤ J z := (le_max_right _ _).trans hJz
  have hy : Y ≤ cutoff z := by
    refine (Nat.le_floor_iff (by positivity)).mpr ?_
    have hj : (Y : ℝ) ≤ J z := (le_max_left _ _).trans hJz
    have H := pow_le_pow_right₀ hJ1 (by decide : 1 ≤ (100 : ℕ))
    rw [pow_one] at H
    exact hj.trans H
  have hy1 : 1 ≤ cutoff z := Nat.floor_pos.mpr (one_le_pow₀ hJ1)
  have hyz : cutoff z ^ 10 ≤ z :=
    (Nat.pow_le_pow_right (by omega : 0 < cutoff z) (by decide : 10 ≤ (13 : ℕ))).trans hz
  have hz4 : z ^ 2 ≤ z ^ 4 := Nat.pow_le_pow_right hz0 (by decide)
  exact ⟨by simpa only [normalizedCount, Nat.cast_pow] using (h _ _ _ hy hyz le_rfl).1,
    by simpa only [normalizedCount, Nat.cast_pow] using (h _ _ _ hy hyz hz4).2⟩

#print axioms square_endpoint_log_power
#print axioms fourth_endpoint_log_power
#print axioms no_common_order
#print axioms no_uniform_order_in_ford_range

end KiwiLean.P11a
