module

public import KiwiLean.P5a.TentProfile
public import KiwiLean.P5a.Query

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From ideal tent densities to integer child allocations

The deterministic contribution of the profile to the second moment,
including the floor in the recursion and the varying factor 1/(k-i).
Here i starts at 0. -/

@[expose] public section

namespace KiwiLean.P5a.Query
open Finset

variable {δ a m D : ℝ} {h k i : ℕ}

/-- Actual number allocated at grid cell i, divided by the child width a. -/
noncomputable def allocatedDensity (σ : Signs) (δ a : ℝ) (h k i N : ℕ) : ℝ :=
  ((N - reserved σ δ h (i / (k : ℝ)) (↑(i + 1 : ℕ) / k) N : ℕ) : ℝ) / a

private theorem reserve_squared {q r : ℝ} (N : ℕ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (((N - ⌊q * N⌋₊ : ℕ) : ℝ) - (1 - q) * r) ^ 2 ≤
      2 + 2 * (1 - q) ^ 2 * ((N : ℝ) - r) ^ 2 := by
  have hN : ⌊q * N⌋₊ ≤ N :=
    (Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg N) hq')).trans_eq (Nat.floor_natCast N)
  rw [Nat.cast_sub hN]
  have h₁ := Nat.floor_le (mul_nonneg hq (Nat.cast_nonneg N))
  have h₂ := Nat.lt_floor_add_one (q * N)
  have h₃ : (q * N - ⌊q * N⌋₊) ^ 2 ≤ (1 : ℝ) :=
    by simpa using pow_le_pow_left₀ (sub_nonneg.mpr h₁) (show q * N - ⌊q * N⌋₊ ≤ (1 : ℝ) by linarith) 2
  linarith only [h₃, sq_nonneg (q * N - ⌊q * N⌋₊ - (1 - q) * ((N : ℝ) - r))]

/-- The drop of the survival ratio is at most 3/(k-i). -/
theorem ratio_grid_drop (σ : Signs) (hd : 0 ≤ δ) (hs : 2 * δ * h ≤ 1 / 2) (hi : i < k) :
    (1 - ratio σ δ h (i / (k : ℝ)) (↑(i + 1 : ℕ) / k)) * ((k : ℝ) - i) ≤ 3 := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hi
  let p := i / (k : ℝ)
  let x := ↑(i + 1 : ℕ) / (k : ℝ)
  have hp : 0 ≤ p := by unfold p; positivity
  have hpx : p < x := (div_lt_div_iff_of_pos_right hk).mpr (by simp)
  have hx : x ≤ 1 := (div_le_one hk).mpr (by exact_mod_cast hi)
  obtain ⟨_, hq, he⟩ := ratio_bounds σ hd hs hp hpx hx
  have hr := (profile_bounds σ hd hs hp (hpx.le.trans hx)).1
  have hstep := (profile_step σ hd hs hp hpx.le).2
  have h₁ := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hq)
  have h₂ : (1 - ratio σ δ h p x) * (1 - p) ≤ 3 * (x - p) := by
    linarith only [h₁, he, hstep]
  have h₃ := mul_le_mul_of_nonneg_right h₂ hk.le
  have h₄ : (x - p) * k = 1 := by
    unfold x p
    rw [sub_mul, div_mul_cancel₀ _ hk.ne', div_mul_cancel₀ _ hk.ne', Nat.cast_succ]
    ring
  have h₅ : (1 - p) * k = (k : ℝ) - i := by
    unfold p
    rw [sub_mul, div_mul_cancel₀ _ hk.ne', one_mul]
  rwa [mul_assoc, mul_assoc, h₄, h₅, mul_one] at h₃

private theorem reserve_squared_grid (σ : Signs) (N : ℕ) (m : ℝ)
    (hd : 0 ≤ δ) (hs : 2 * δ * h ≤ 1 / 2) (hi : i < k) :
    let p := i / (k : ℝ)
    let x := ↑(i + 1 : ℕ) / (k : ℝ)
    (((N - reserved σ δ h p x N : ℕ) : ℝ) -
      m * (profile σ δ h p - profile σ δ h x)) ^ 2 ≤
    2 + 18 * (((N : ℝ) - m * profile σ δ h p) / ((k : ℝ) - i)) ^ 2 := by
  intro p x
  have hk : 0 < (k : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hi
  have hp : 0 ≤ p := by unfold p; positivity
  have hpx : p < x := (div_lt_div_iff_of_pos_right hk).mpr (by simp)
  have hx : x ≤ 1 := (div_le_one hk).mpr (by exact_mod_cast hi)
  obtain ⟨hq, hq', he⟩ := ratio_bounds σ hd hs hp hpx hx
  have hi' : 0 < (k : ℝ) - i := sub_pos.mpr (by exact_mod_cast hi)
  have h₁ : 1 - ratio σ δ h p x ≤ 3 / ((k : ℝ) - i) :=
    (le_div_iff₀ hi').mpr (ratio_grid_drop σ hd hs hi)
  have h₂ := pow_le_pow_left₀ (sub_nonneg.mpr hq') h₁ 2
  rw [show m * (profile σ δ h p - profile σ δ h x) =
    (1 - ratio σ δ h p x) * (m * profile σ δ h p) by rw [← he]; ring]
  apply le_trans (reserve_squared N hq hq')
  rw [div_pow] at h₂ ⊢
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg ((N : ℝ) - m * profile σ δ h p))
  simp only [div_eq_mul_inv] at h₃ ⊢
  linarith only [h₃]

/-- The rounded allocation differs from the desired density by the
profile contribution, one floor error, and an attenuated count error. -/
theorem allocatedDensity_error (σ : Signs) (N : ℕ)
    (ha : 0 < a) (hm : m = D * k * a)
    (hd : 0 ≤ δ) (hs : 2 * δ * h ≤ 1 / 2) (hi : i < k) :
    (allocatedDensity σ δ a h k i N - D) ^ 2 ≤
      2 * (childDensity σ δ D h k i - D) ^ 2 + 4 / a ^ 2 +
      (36 / a ^ 2) * (((N : ℝ) - m * profile σ δ h (i / (k : ℝ))) / ((k : ℝ) - i)) ^ 2 := by
  have hr := reserve_squared_grid σ N m hd hs hi
  have h₁ : (allocatedDensity σ δ a h k i N - childDensity σ δ D h k i) ^ 2 ≤
      (2 + 18 * (((N : ℝ) - m * profile σ δ h (i / (k : ℝ))) / ((k : ℝ) - i)) ^ 2) / a ^ 2 := by
    apply le_trans _ (div_le_div_of_nonneg_right hr (sq_nonneg a))
    apply le_of_eq
    rw [← div_pow]
    congr 1
    unfold allocatedDensity childDensity
    rw [hm]
    field_simp
  simp only [div_eq_mul_inv] at h₁ ⊢
  linarith only [h₁, sq_nonneg (allocatedDensity σ δ a h k i N -
    2 * childDensity σ δ D h k i + D)]

/-- The full pathwise second-moment reduction, valid for arbitrary active
counts. Only their weighted squared errors remain to be averaged over the
random forest. -/
theorem allocatedDensity_energy (σ : Signs) (N : ℕ → ℕ)
    (ha : 0 < a) (hm : m = D * k * a) (hk : 0 < k) (hg : TentGrid k h)
    (hd : 0 ≤ δ) (hs : 2 * δ * h ≤ 1 / 2) :
    (∑ i ∈ range k, (allocatedDensity σ δ a h k i (N i) - D) ^ 2) / k ≤
      8 * D ^ 2 * δ ^ 2 * h + 4 / a ^ 2 +
      (36 / a ^ 2) * (∑ i ∈ range k,
        (((N i : ℝ) - m * profile σ δ h (i / (k : ℝ))) / ((k : ℝ) - i)) ^ 2) / k := by
  have hsum := sum_le_sum (s := range k) fun i hi =>
    allocatedDensity_error σ (N i) ha hm hd hs (mem_range.mp hi)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul] at hsum
  apply le_trans (div_le_div_of_nonneg_right hsum (by positivity))
  rw [add_div, add_div, mul_div_assoc, childDensity_energy σ δ D hk hg,
    mul_div_cancel_left₀ _ (by positivity)]
  exact le_of_eq (by ring)

end KiwiLean.P5a.Query
