import KiwiLean.P11a.PrimeReciprocal

/-! The exact logarithmic scales for the small-prime interval. -/

namespace KiwiLean.P11a
open Filter Real Asymptotics
open scoped Topology

/-- Reciprocal mass of the small primes used at both endpoints. -/
theorem primeMass_small_eventually :
    ∀ᶠ z : ℝ in atTop,
      log (log z) / 2 ≤ primeMass ((log (log z))^100)
        (z ^ ((log (log z))^30)⁻¹) := by
  let J : ℝ → ℝ := fun z => log (log z)
  let C := log 4 + 6 + Mertens.E₁
  have hJ : Tendsto J atTop atTop := tendsto_log_atTop.comp tendsto_log_atTop
  have hpow := (isLittleO_pow_log_id_atTop (n := 31)).comp_tendsto tendsto_log_atTop
  have hgrow := hpow.def (by norm_num : (0 : ℝ) < 1 / 100)
  have hlo := (isLittleO_pow_log_id_atTop (n := 1)).comp_tendsto hJ
  have hsmall := hlo.def (by norm_num : (0 : ℝ) < 1 / 124)
  have hlogJ : Tendsto (fun z => 100 * log (J z)) atTop atTop :=
    (tendsto_log_atTop.comp hJ).const_mul_atTop (by norm_num)
  have hErr : Tendsto (fun z => 2 * C / (100 * log (J z))) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using hlogJ.inv_tendsto_atTop.const_mul (2 * C)
  have hErr' := hErr.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hgrow, hsmall, hErr', hJ.eventually (eventually_ge_atTop (4 * log 100 + 32)),
    eventually_gt_atTop (1 : ℝ)] with z hzpow hzlog hzerr hzJ hz
  have h100 : 0 ≤ log 100 := log_nonneg (by norm_num)
  have hJ₀ : 0 < J z := by linarith
  have hJ₁ : 1 < J z := by linarith
  have hL := log_pos hz
  have hℓ := log_pos hJ₁
  have ht : 0 < (J z ^ 30)⁻¹ := by positivity
  have hz0 : 0 < z := by linarith
  have hyLog : log (J z ^ 100) = 100 * log (J z) := by rw [Real.log_pow]; norm_num
  have htopLog : log (z ^ (J z ^ 30)⁻¹) = (J z ^ 30)⁻¹ * log z := log_rpow hz0 _
  have hg : J z ^ 31 ≤ (1 / 100) * log z := by
    simpa only [Function.comp_apply, id_eq, Real.norm_eq_abs,
      abs_of_pos (pow_pos hJ₀ _), abs_of_pos hL, J] using hzpow
  have ha : J z ^ 100 ≤ z ^ (J z ^ 30)⁻¹ := by
    apply (log_le_log_iff (by positivity) (rpow_pos_of_pos hz0 _)).mp
    rw [hyLog, htopLog, inv_mul_eq_div, le_div_iff₀ (pow_pos hJ₀ _)]
    have hk : log (J z) ≤ J z := by linarith [log_le_sub_one_of_pos hJ₀]
    calc
      _ ≤ 100 * J z * J z ^ 30 := by gcongr
      _ ≤ _ := by linear_combination 100 * hg
  have htwo : 2 ≤ J z ^ 100 := by
    have hJ₂ : 2 ≤ J z := by linarith
    calc
      _ ≤ (2 : ℝ) ^ 100 := by norm_num
      _ ≤ _ := by gcongr
  have hM := primeMass_error htwo ha
  have hmain : log (log (z ^ (J z ^ 30)⁻¹)) = J z - 30 * log (J z) := by
    rw [htopLog, log_mul ht.ne' hL.ne', log_inv, log_pow]
    simp [J]
    ring
  have hsm : log (J z) ≤ (1 / 124) * J z := by
    simpa only [Function.comp_apply, id_eq, pow_one, Real.norm_eq_abs,
      abs_of_pos hℓ, abs_of_pos hJ₀] using hzlog
  have haux : log (100 * log (J z)) ≤ log 100 + log (J z) := by
    rw [log_mul (by norm_num) hℓ.ne']
    linarith [log_le_sub_one_of_pos hℓ]
  rw [hmain, hyLog] at hM
  change 2 * (log 4 + 6 + Mertens.E₁) / (100 * log (J z)) < 1 at hzerr
  have hneg := neg_le_abs (primeMass (J z ^ 100) (z ^ (J z ^ 30)⁻¹) -
    (J z - 30 * log (J z) - log (100 * log (J z))))
  change J z / 2 ≤ primeMass (J z ^ 100) (z ^ (J z ^ 30)⁻¹)
  linarith [hneg.trans hM]

#print axioms primeMass_small_eventually

end KiwiLean.P11a
