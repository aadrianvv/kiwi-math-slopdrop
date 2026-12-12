import MahlerRadialOrbit

namespace KiwiLean.P3a
open Filter

/-- Turn the radial order estimate for a nonzero state into the sharp
bound on its limiting recurrence multiplier. -/
theorem radial_multiplier_bound {β d : ℕ} (hβ : 1 < β) (hd : 0 < d) {ζ : ℂ}
    (hζ : ‖ζ‖=1) (F H : ℂ → ℂ) (hH : ContinuousAt H ζ) (C : ℝ)
    (hnz : ∀ᶠ n in atTop, F (mahlerRadialOrbit β ζ n) ≠ 0)
    (hrec : ∀ᶠ n in atTop, F (mahlerRadialOrbit β ζ (n+1)) =
      H (mahlerRadialOrbit β ζ (n+1)) * F (mahlerRadialOrbit β ζ n))
    (hbound : ∀ᶠ n in atTop,
      (1-‖mahlerRadialOrbit β ζ n‖)*‖F (mahlerRadialOrbit β ζ n)‖^d ≤ C) :
    ‖H ζ‖ ≤ (β : ℝ)^((d : ℝ)⁻¹) := by
  let z := mahlerRadialOrbit β ζ
  let u (n : ℕ) := ‖F (z n)‖^d
  let s (n : ℕ) := ‖H (z (n+1))‖^d
  have hb : 0 < (β : ℝ) := by exact_mod_cast (show 0 < β by omega)
  have hc : 0 < (d : ℝ) := by exact_mod_cast hd
  have hz : Tendsto (fun n : ℕ => z (n+1)) atTop (nhds ζ) :=
    (mahlerRadialOrbit_tendsto hβ ζ).comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto s atTop (nhds (‖H ζ‖^d)) := ((hH.tendsto.comp hz).norm.pow d)
  have hug : ∀ᶠ n in atTop, u n ≤ (2*max 1 C) * (β : ℝ)^n := by
    filter_upwards [hbound] with n hn
    have Hgap := (mahlerRadialOrbit_gap hβ hζ n).2
    have H := (mul_le_mul_of_nonneg_right Hgap (pow_nonneg (norm_nonneg (F (z n))) _)).trans hn
    change ((β : ℝ)⁻¹)^n/2 * u n ≤ C at H
    rw [inv_pow, inv_eq_one_div, div_div, div_mul_eq_mul_div, one_mul] at H
    have H' := (div_le_iff₀ (by positivity : 0 < (β : ℝ)^n*2)).mp H
    have HH : C * ((β : ℝ)^n * 2) ≤ (2*max 1 C) * (β : ℝ)^n := by
      rw [show (2 * max 1 C) * (β : ℝ)^n = max 1 C * ((β : ℝ)^n*2) by ring]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact H'.trans HH
  have hpow : ‖H ζ‖^d ≤ (β : ℝ) := by
    apply geometric_multiplier_le_growth u s _ _ (2*max 1 C) hb (by positivity) hlim ?_ ?_ hug
    · exact hnz.mono fun _ h => pow_pos (norm_pos_iff.mpr h) _
    · exact hrec.mono fun _ h => by dsimp [u,s,z]; rw [h,norm_mul,mul_pow]
  have H := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hpow (inv_nonneg.mpr hc.le)
  rw [←Real.rpow_natCast_mul (norm_nonneg _), mul_inv_cancel₀ hc.ne',Real.rpow_one] at H
  exact H

#print axioms radial_multiplier_bound
end KiwiLean.P3a
