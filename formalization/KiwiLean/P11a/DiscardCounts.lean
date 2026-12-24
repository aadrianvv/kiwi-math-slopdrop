import KiwiLean.P11a.UpperProfiles
import KiwiLean.P11a.UpperScales
import KiwiLean.P11a.OversizePowers
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Upper counts for the three discard families handled without leaving
a last prime: small integers, oversize powers and large prime squares. -/

namespace KiwiLean.P11a
open Finset Filter Asymptotics
open scoped BigOperators Topology

noncomputable def smallIntegerDiscard (x z : ℕ) : Finset ℕ :=
  Ioc 0 ⌊(x : ℝ) / L z ^ 2⌋₊

theorem smallIntegerDiscard_card_le {x z : ℕ} (hL : 1 ≤ L z) :
    ((smallIntegerDiscard x z).card : ℝ) ≤ x / L z := by
  unfold smallIntegerDiscard
  rw [Nat.card_Ioc, Nat.sub_zero]
  have hL0 : 0 < L z := by linarith
  refine (Nat.floor_le (by positivity)).trans ?_
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg x) hL0 (by nlinarith)

def largeSquareDiscard (x T : ℕ) : Finset ℕ :=
  (Ioc T x).biUnion (fun p => (Ioc 0 x).filter (fun n => p^2 ∣ n))

theorem mem_largeSquareDiscard {x T n p : ℕ} (hn : 0 < n) (hnx : n ≤ x)
    (hp : T < p) (hdiv : p^2 ∣ n) : n ∈ largeSquareDiscard x T := by
  have hp0 : 0 < p := by omega
  have hp2 := Nat.le_of_dvd hn hdiv
  have hpx : p ≤ x := by
    have H := Nat.pow_le_pow_right hp0 (show 1 ≤ (2 : ℕ) by decide)
    simpa using H.trans (hp2.trans hnx)
  exact mem_biUnion.mpr ⟨p, mem_Ioc.mpr ⟨hp,hpx⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn,hnx⟩,hdiv⟩⟩

/-- All large square divisors, even composite squares, cost at most x/T. -/
theorem largeSquareDiscard_card_le (x T : ℕ) (hT : 0 < T) :
    ((largeSquareDiscard x T).card : ℝ) ≤ (x : ℝ) / T := by
  calc
    _ ≤ ∑ p ∈ Ioc T x, (((Ioc 0 x).filter (fun n => p^2 ∣ n)).card : ℝ) := by
      exact_mod_cast (show (largeSquareDiscard x T).card ≤ _ from card_biUnion_le)
    _ ≤ ∑ p ∈ Ioc T x, (x : ℝ) * ((p : ℝ)^2)⁻¹ := by
      apply sum_le_sum
      intro p hp
      rw [Nat.Ioc_filter_dvd_card_eq_div]
      have H := Nat.cast_div_le (α := ℝ) (m := x) (n := p ^ 2)
      push_cast at H
      simpa only [div_eq_mul_inv] using H
    _ = (x : ℝ) * (∑ p ∈ Ioc T x, ((p : ℝ)^2)⁻¹) := (mul_sum ..).symm
    _ ≤ (x : ℝ) / T := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inverse_square_Ioc_le hT) (Nat.cast_nonneg x)

private theorem eventually_finalThreshold_ge_L :
    ∀ᶠ z : ℕ in atTop, L z ≤ (finalThreshold z : ℝ) := by
  have h := ((isLittleO_log_rpow_atTop (r := 1 / 20) (by norm_num)).comp_tendsto
    tendsto_natCast_atTop_atTop).def (show (0 : ℝ) < 1 / 2 by norm_num)
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, hL.eventually (eventually_ge_atTop 1)] with z hz hLz
  change ‖L z‖ ≤ (1 / 2 : ℝ) * ‖(z : ℝ) ^ (1 / 20 : ℝ)‖ at hz
  have H : L z ≤ (1 / 2 : ℝ) * (z : ℝ) ^ (1 / 20 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg
      (show 0 ≤ L z by linarith), abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg z) _)]
      using hz
  have hf : (z : ℝ) ^ (1 / 20 : ℝ) < (finalThreshold z : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

theorem largeSquareDiscard_card_eventually :
    ∀ᶠ z : ℕ in atTop, ∀ x : ℕ,
      ((largeSquareDiscard x (finalThreshold z)).card : ℝ) ≤ (x : ℝ) / L z := by
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_finalThreshold_ge_L, hL.eventually (eventually_gt_atTop 0)] with z hz hLz x
  have hT : (0 : ℝ) < finalThreshold z := hLz.trans_le hz
  exact (largeSquareDiscard_card_le x _ (by exact_mod_cast hT)).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg x) hLz hz)

theorem oversizePowerDiscard_card_eventually :
    ∀ᶠ z : ℕ in atTop, ∀ x : ℕ,
      ((oversizePowerMultiples x z).card : ℝ) ≤
        (x : ℝ) / L z * oversizePowerConstant := by
  have h := ((isLittleO_log_rpow_atTop (r := 1 / 4) (by norm_num)).comp_tendsto
    tendsto_natCast_atTop_atTop).def (show (0 : ℝ) < 1 by norm_num)
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, hL.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (0 : ℕ)] with z hz hLz hz0 x
  have hzR : (0 : ℝ) < z := by exact_mod_cast hz0
  change ‖L z‖ ≤ (1 : ℝ) * ‖(z : ℝ) ^ (1 / 4 : ℝ)‖ at hz
  have H : L z ≤ (z : ℝ) ^ (1 / 4 : ℝ) := by
    simpa only [one_mul, Real.norm_eq_abs, abs_of_pos hLz,
      abs_of_pos (Real.rpow_pos_of_pos hzR _)] using hz
  have hC : 0 ≤ oversizePowerConstant := by
    have Hc := (Nat.cast_nonneg (oversizePowerMultiples 1 1).card :
      (0 : ℝ) ≤ (oversizePowerMultiples 1 1).card).trans
      (oversizePowerMultiples_card_le 1 1 (by decide))
    simpa using Hc
  refine (oversizePowerMultiples_card_le x z hz0).trans ?_
  rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.rpow_neg hzR.le, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (inv_anti₀ hLz H) (Nat.cast_nonneg x)) hC

theorem lt_of_not_mem_smallIntegerDiscard {x z n : ℕ} (hn : 0 < n)
    (h : n ∉ smallIntegerDiscard x z) : (x : ℝ) / L z ^ 2 < n := by
  apply Nat.lt_of_floor_lt
  exact lt_of_not_ge (fun hh => h (mem_Ioc.mpr ⟨hn,hh⟩))

#print axioms smallIntegerDiscard_card_le
#print axioms largeSquareDiscard_card_eventually
#print axioms oversizePowerDiscard_card_eventually

end KiwiLean.P11a
