import KiwiLean.P11a.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scale comparisons for discarding small integers and finding the prime
to be left to the end. The same logarithmic inequality also handles the
near-top factor argument at the square endpoint. -/

namespace KiwiLean.P11a
open Filter Asymptotics
open scoped Topology

noncomputable def eta (z : ℕ) : ℝ := (J z ^ 30)⁻¹

/-- Powers of the iterated logarithm are dominated even after subtracting
the moving amount (eta) from the exponent of (z). -/
theorem upper_scale_comparison :
    ∀ᶠ z : ℕ in atTop, ∀ a : ℕ, a ≤ 1300 → ∀ b : ℝ, b ≤ 2 - eta z →
      J z ^ a * (z : ℝ) ^ b * L z ^ 2 < (z : ℝ) ^ 2 := by
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.comp hL
  have hsmall := ((Real.isLittleO_pow_log_id_atTop (n := 31)).comp_tendsto hL).def
    (show (0 : ℝ) < 1 / 1400 by norm_num)
  filter_upwards [hsmall, hL.eventually (eventually_gt_atTop 1),
    hJ.eventually (eventually_gt_atTop 1), eventually_gt_atTop (1 : ℕ)] with z hz hLz hJz hz1
  intro a ha b hb
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hl0 : 0 < L z := by linarith
  have hj0 : 0 < J z := by linarith
  have hpow : J z ^ 31 ≤ (1 / 1400 : ℝ) * L z := by
    change ‖J z ^ 31‖ ≤ (1 / 1400 : ℝ) * ‖L z‖ at hz
    simpa only [Function.comp_apply, id_eq, Real.norm_eq_abs, abs_of_pos hl0,
      abs_of_nonneg (pow_nonneg hj0.le _)] using hz
  have heta : 1400 * J z ≤ eta z * L z := by
    unfold eta
    rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hj0 _)]
    rw [show (1400 : ℝ) * J z * J z ^ 30 = 1400 * J z ^ 31 by ring]
    linarith
  have hjlog : Real.log (J z) ≤ J z := Real.log_le_self hj0.le
  have hcoeff : (a : ℝ) ≤ 1300 := by exact_mod_cast ha
  have hlog : (a : ℝ) * Real.log (J z) + b * L z + 2 * J z < 2 * L z := by
    have h1 := mul_le_mul_of_nonneg_left hjlog (by positivity : 0 ≤ (a : ℝ))
    have h2 := mul_le_mul_of_nonneg_right hcoeff hj0.le
    have h3 := mul_le_mul_of_nonneg_right hb hl0.le
    nlinarith
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hz0,
    Real.log_pow, Real.log_pow]
  exact hlog

/-- The admissibility condition needed by the small-prime product lemma. -/
theorem upper_cutoff_admissible :
    ∀ᶠ z : ℕ in atTop, cutoff z ^ 13 ≤ z := by
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.comp hL
  filter_upwards [upper_scale_comparison, hL.eventually (eventually_gt_atTop 1),
    hJ.eventually (eventually_gt_atTop 1), eventually_gt_atTop (0 : ℕ)] with z hz hLz hJz hz0
  have hj0 : 0 < J z := by linarith
  have hη : eta z ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hJz.le)
  have h := hz 1300 le_rfl 1 (by linarith)
  rw [Real.rpow_one] at h
  have hL2 : 1 ≤ L z ^ 2 := one_le_pow₀ hLz.le
  have hzR : 0 < (z : ℝ) := by exact_mod_cast hz0
  have hpow : J z ^ 1300 ≤ (z : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_left hL2
      (show 0 ≤ J z ^ 1300 * (z : ℝ) by positivity)
    have h₂ : J z ^ 1300 * (z : ℝ) ≤ (z : ℝ) * z := by rw [← pow_two]; linarith
    exact (mul_le_mul_iff_of_pos_right hzR).mp h₂
  have hc : (cutoff z : ℝ) ≤ J z ^ 100 := Nat.floor_le (pow_nonneg hj0.le _)
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (cutoff z : ℝ)) hc 13
  rw [← pow_mul] at hh
  exact_mod_cast hh.trans hpow

/-- The factor left to the end is required to exceed this integer threshold. -/
noncomputable def finalThreshold (z : ℕ) : ℕ := ⌊(z : ℝ) ^ (1 / 20 : ℝ)⌋₊

/-- With no high factors, at most one large middle occurrence gives a
product below the lower edge of the retained integer count. -/
theorem leave_one_scale :
    ∀ᶠ z : ℕ in atTop, ((cutoff z ^ 12 * z * finalThreshold z ^ 10 : ℕ) : ℝ) <
      (z : ℝ) ^ 2 / L z ^ 2 := by
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.comp hL
  filter_upwards [upper_scale_comparison, hL.eventually (eventually_gt_atTop 1),
    hJ.eventually (eventually_gt_atTop 2), eventually_gt_atTop (0 : ℕ)] with z hz hLz hJz hz0
  have hj0 : 0 < J z := by linarith
  have hzR : 0 < (z : ℝ) := by exact_mod_cast hz0
  have hη : eta z ≤ 1 / 2 := by
    unfold eta
    have H := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hJz.le 30
    rw [one_div]
    exact (inv_le_inv₀ (pow_pos hj0 30) (by norm_num : (0 : ℝ) < 2)).mpr
      (by norm_num at H ⊢; linarith)
  have hc : (cutoff z : ℝ) ≤ J z ^ 100 := Nat.floor_le (pow_nonneg hj0.le _)
  have ht : (finalThreshold z : ℝ) ≤ (z : ℝ) ^ (1 / 20 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hzR.le _)
  have hcut := pow_le_pow_left₀ (by positivity : 0 ≤ (cutoff z : ℝ)) hc 12
  rw [← pow_mul] at hcut
  have hth := pow_le_pow_left₀ (by positivity : 0 ≤ (finalThreshold z : ℝ)) ht 10
  rw [← Real.rpow_natCast ((z : ℝ) ^ (1 / 20 : ℝ)) 10, ← Real.rpow_mul hzR.le] at hth
  norm_num at hth
  have h := hz 1200 (by decide) (3 / 2) (by linarith)
  push_cast
  apply (lt_div_iff₀ (by positivity : 0 < L z ^ 2)).mpr
  calc
    _ ≤ J z ^ 1200 * (z : ℝ) * (z : ℝ) ^ (1 / 2 : ℝ) * L z ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right hcut hzR.le) hth (by positivity)
          (by positivity)) (by positivity)
    _ = J z ^ 1200 * (z : ℝ) ^ (3 / 2 : ℝ) * L z ^ 2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hzR, Real.rpow_one]; ring
    _ < _ := h

#print axioms upper_scale_comparison
#print axioms upper_cutoff_admissible
#print axioms leave_one_scale

end KiwiLean.P11a
