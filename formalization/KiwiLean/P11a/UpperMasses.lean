import KiwiLean.P11a.PaddedProfiles
import KiwiLean.P11a.UpperScales
import KiwiLean.P11a.PrimeReciprocal

/-! Explicit bounds on the masses in the padded profiles, including the
short top band and the middle band above the moving small-prime cutoff. -/

namespace KiwiLean.P11a
open Finset Filter Asymptotics
open scoped BigOperators Topology

noncomputable def upperMassError : ℝ := 2 * (Real.log 4 + 6 + Mertens.E₁)

theorem upperMassError_nonneg : 0 ≤ upperMassError := by
  have H := (abs_nonneg _).trans (primeMass_error (a := 2) (b := 2) le_rfl le_rfl)
  simpa [upperMassError] using (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp H

private theorem tendsto_L : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem tendsto_J : Tendsto J atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_L

private theorem tendsto_logJ : Tendsto (fun z : ℕ => Real.log (J z)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_J

private theorem etaL_ge_J_eventually :
    ∀ᶠ z : ℕ in atTop, J z ≤ eta z * L z := by
  have h := ((Real.isLittleO_pow_log_id_atTop (n := 31)).comp_tendsto tendsto_L).def
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h, tendsto_L.eventually (eventually_gt_atTop 0),
    tendsto_J.eventually (eventually_gt_atTop 0)] with z hz hLz hJz
  change ‖J z ^ 31‖ ≤ (1 : ℝ) * ‖L z‖ at hz
  have hh : J z ^ 31 ≤ L z := by
    simpa [Real.norm_eq_abs, abs_of_pos hJz, abs_of_pos hLz] using hz
  unfold eta
  rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hJz _)]
  simpa only [← pow_succ'] using hh

theorem upper_low_mass :
    ∀ᶠ z : ℕ in atTop, slotMass (Icc 1 (cutoff z ^ 12), 1) ≤ 1201 * Real.log (J z) := by
  filter_upwards [tendsto_J.eventually (eventually_ge_atTop 2),
    tendsto_logJ.eventually (eventually_ge_atTop 1)] with z hJ hlog
  have hJ0 : 0 < J z := by linarith
  have hc : (cutoff z : ℝ) ≤ J z ^ 100 := Nat.floor_le (pow_nonneg hJ0.le _)
  have hc0 : (0 : ℝ) < cutoff z := by
    exact_mod_cast (Nat.floor_pos.mpr (one_le_pow₀ (by linarith : 1 ≤ J z)) : 0 < cutoff z)
  have h := Real.log_le_log hc0 hc
  rw [Real.log_pow] at h
  norm_num at h
  have hl := lowSlotMass_le (cutoff z)
  linarith

theorem upper_medium_mass :
    ∀ᶠ z : ℕ in atTop,
      primeMass ((z : ℝ) ^ eta z) z ≤ (30 + upperMassError) * Real.log (J z) := by
  filter_upwards [etaL_ge_J_eventually, tendsto_J.eventually (eventually_ge_atTop 2),
    tendsto_logJ.eventually (eventually_ge_atTop 1), eventually_gt_atTop (1 : ℕ)] with z hηL hJ hlog hz
  have hzR : (1 : ℝ) < z := by exact_mod_cast hz
  have hz0 : (0 : ℝ) < z := by linarith
  have hη : 0 < eta z := by unfold eta; positivity
  have hη' : eta z ≤ 1 := by unfold eta; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have h₂ : (2 : ℝ) ≤ (z : ℝ) ^ eta z := by
    apply (Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos hz0 _)).mp
    rw [Real.log_rpow hz0]
    change Real.log 2 ≤ eta z * L z
    have H := Real.log_le_self (show (0 : ℝ) ≤ 2 by norm_num)
    linarith
  have H := primeMass_rpow_error hzR hη hη' h₂
  rw [Real.rpow_one, one_div, Real.log_inv] at H
  have hlogη : Real.log (eta z) = -(30 * Real.log (J z)) := by
    simp [eta, Real.log_pow]
  rw [hlogη, neg_neg] at H
  have hE : upperMassError / (eta z * L z) ≤ upperMassError * Real.log (J z) := by
    calc
      _ ≤ upperMassError / 1 := div_le_div_of_nonneg_left upperMassError_nonneg (by norm_num) (by linarith)
      _ ≤ _ := by rw [div_one]; nlinarith [mul_nonneg upperMassError_nonneg (show 0 ≤ Real.log (J z) - 1 by linarith)]
  change |primeMass ((z : ℝ) ^ eta z) z - 30 * Real.log (J z)| ≤ upperMassError / (eta z * L z) at H
  have Hu := (abs_le.mp H).2
  linarith

/-- All middle primes cost O(J); using a fixed initial cutoff simplifies
this upper bound, which also applies to the small subinterval. -/
theorem upper_middle_mass :
    ∀ᶠ z : ℕ in atTop,
      primeMass (cutoff z) z ≤ (1 + |Real.log (Real.log 2)| + upperMassError / Real.log 2) * J z := by
  filter_upwards [tendsto_J.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop (2 : ℕ)] with z hJ hz
  have hy : (2 : ℝ) ≤ cutoff z := by
    have hpos : 0 ≤ J z ^ 100 := by positivity
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hJ 100
    have h2 : (2 : ℝ) ≤ J z ^ 100 := (by norm_num : (2 : ℝ) ≤ (2 : ℝ)^100).trans h
    exact_mod_cast ((Nat.le_floor_iff hpos).mpr (by exact_mod_cast h2) : 2 ≤ cutoff z)
  have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hsub : intervalPrimes (cutoff z) z ⊆ intervalPrimes 2 z := by
    intro p hp
    obtain ⟨hp',hlo,hup⟩ := (mem_intervalPrimes (by positivity)).mp hp
    exact (mem_intervalPrimes (by norm_num)).mpr ⟨hp', hy.trans_lt hlo, hup⟩
  have hsmall : primeMass (cutoff z) z ≤ primeMass 2 z := by
    unfold primeMass
    exact sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
  have H := (abs_le.mp (primeMass_error (a := 2) le_rfl hzR)).2
  change primeMass 2 z - (J z - Real.log (Real.log 2)) ≤ upperMassError / Real.log 2 at H
  have hC : 0 ≤ |Real.log (Real.log 2)| + upperMassError / Real.log 2 := by
    exact add_nonneg (abs_nonneg _) (div_nonneg upperMassError_nonneg (Real.log_pos (by norm_num)).le)
  nlinarith [neg_abs_le (Real.log (Real.log 2)), mul_nonneg hC (show 0 ≤ J z - 1 by linarith)]

theorem upper_high_mass :
    ∀ᶠ z : ℕ in atTop, primeMass z ((z : ℝ)^4) ≤ Real.log 4 + upperMassError := by
  filter_upwards [tendsto_L.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (2 : ℕ)] with z hL hz
  have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have H := (abs_le.mp (primeMass_rpow_error
    (z := (z : ℝ)) (s := 1) (t := 4) (by linarith) (by norm_num)
    (by norm_num) (by simpa only [Real.rpow_one] using hzR))).2
  rw [Real.rpow_one, div_one, one_mul] at H
  have hh : upperMassError / L z ≤ upperMassError := by
    simpa only [div_one] using
      div_le_div_of_nonneg_left upperMassError_nonneg (by norm_num : (0 : ℝ) < 1) hL
  have HH : primeMass z ((z : ℝ) ^ 4) - Real.log 4 ≤ upperMassError / L z := by
    norm_num [upperMassError, L, Real.rpow_natCast] at H ⊢
    exact H
  linarith

theorem upper_top_mass :
    ∀ᶠ z : ℕ in atTop, primeMass ((z : ℝ) ^ (1 - 20 * eta z)) z ≤
      (40 + 2 * upperMassError) * eta z := by
  filter_upwards [etaL_ge_J_eventually, tendsto_L.eventually (eventually_ge_atTop 4),
    tendsto_J.eventually (eventually_ge_atTop 40),
    eventually_ge_atTop (2 : ℕ)] with z hηL hL hJ hz
  have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hz0 : (0 : ℝ) < z := by linarith
  have hL0 : 0 < L z := by linarith
  have hJ0 : 0 < J z := by linarith
  have hη : 0 ≤ eta z := by unfold eta; positivity
  have hη' : eta z ≤ (1 / 40 : ℝ) := by
    unfold eta
    rw [one_div]
    refine (inv_le_inv₀ (pow_pos hJ0 30) (by norm_num)).mpr ?_
    have hp := pow_le_pow_right₀ (by linarith : 1 ≤ J z) (by decide : 1 ≤ (30 : ℕ))
    rw [pow_one] at hp
    exact hJ.trans hp
  have hs : (1 / 2 : ℝ) ≤ 1 - 20 * eta z := by linarith
  have h₂ : (2 : ℝ) ≤ (z : ℝ) ^ (1 - 20 * eta z) := by
    apply (Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos hz0 _)).mp
    rw [Real.log_rpow hz0]
    change Real.log 2 ≤ (1 - 20 * eta z) * L z
    have H := Real.log_le_self (show (0 : ℝ) ≤ 2 by norm_num)
    have Hs := mul_le_mul_of_nonneg_right hs hL0.le
    linarith
  have H := primeMass_top_exception (by linarith : (1 : ℝ) < z) hη hη' h₂
  have hE : 1 / L z ≤ eta z := (div_le_iff₀ hL0).mpr (by linarith)
  have he := mul_le_mul_of_nonneg_left hE (show 0 ≤ 2 * upperMassError by linarith [upperMassError_nonneg])
  change primeMass ((z : ℝ) ^ (1 - 20 * eta z)) z ≤
    40 * eta z + 4 * (Real.log 4 + 6 + Mertens.E₁) / L z at H
  dsimp [upperMassError] at he ⊢
  linarith [show 4 * (Real.log 4 + 6 + Mertens.E₁) / L z =
    (2 * (2 * (Real.log 4 + 6 + Mertens.E₁))) * (1 / L z) by ring]

#print axioms upper_low_mass
#print axioms upper_medium_mass
#print axioms upper_middle_mass
#print axioms upper_high_mass
#print axioms upper_top_mass

end KiwiLean.P11a
