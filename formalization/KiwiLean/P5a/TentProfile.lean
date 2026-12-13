module

public import KiwiLean.P5a.Tent
public import KiwiLean.P5a.QueryProfile

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact energy of the sampled survival profile

The signs in the survival profile may be chosen adaptively. All formulas
hold identically for every transcript, including at shared tent boundaries. -/

@[expose] public section

namespace KiwiLean.P5a.Query
open Finset

variable {j b i k h : ℕ} {x : ℝ}

/-- Either adjacent block gives the correct value at a shared endpoint,
regardless of the two signs. -/
theorem bump_on_closed_cell (σ : Signs) (hx : left j b ≤ x)
    (hx' : x ≤ left j b + width j) :
    bump σ j x = (if σ j b then (1 : ℝ) else -1) *
      (2 * min (x - left j b) (left j b + width j - x)) := by
  have hw := width_pos j
  have hx₀ := (left_nonneg _ _).trans hx
  rcases hx'.eq_or_lt with he | he
  · have he' : x = left j (b + 1) := by rw [he, left, left, Nat.cast_succ]; ring
    have hc : cell j x = b + 1 := by
      rw [cell, he', left, mul_div_cancel_right₀ _ hw.ne', Nat.floor_natCast]
    have ht : tent j x = 0 := by
      rw [tent, hc, he']
      simp [min_eq_left hw.le]
    rw [bump, ht]
    simp [he, min_eq_right hw.le]
  · have hc : cell j x = b := by
      apply (Nat.floor_eq_iff (div_nonneg hx₀ hw.le)).mpr
      rw [le_div_iff₀ hw, div_lt_iff₀ hw, add_mul, one_mul]
      exact ⟨hx, he⟩
    unfold bump tent
    rw [hc]
    split <;> ring

private theorem grid_width (hg : TentGrid k h) (hj : j < h) :
    (k : ℝ) * width j = 2 * tentHalf k j := by
  have he : (k : ℝ) = (2 * (tentHalf k j : ℝ)) * ↑(16 ^ j : ℕ) := by
    exact_mod_cast (hg.width hj).symm
  rw [he, mul_assoc, width_grid, mul_one]

private theorem grid_bump (σ : Signs) (hk : 0 < k) (hg : TentGrid k h) (hj : j < h)
    (b : ℕ) (hi : i ≤ 2 * tentHalf k j) :
    (k : ℝ) * bump σ j (↑(b * (2 * tentHalf k j) + i : ℕ) / k) =
      (if σ j b then (1 : ℝ) else -1) *
      (2 * min (i : ℝ) (2 * tentHalf k j - i)) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hw := grid_width hg hj
  let x := ↑(b * (2 * tentHalf k j) + i : ℕ) / (k : ℝ)
  have hx : k * (x - left j b) = (i : ℝ) := by
    unfold x left
    rw [mul_sub, mul_div_cancel₀ _ hk'.ne', mul_left_comm (k : ℝ) (b : ℝ), hw]
    push_cast
    ring
  have hx' : k * (left j b + width j - x) = (2 : ℝ) * tentHalf k j - i := by
    linarith only [hx, hw]
  have h₁ : left j b ≤ x := sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (hx.ge.trans' (Nat.cast_nonneg i)) hk')
  have h₂ : x ≤ left j b + width j := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hk'
    rw [hx']
    exact sub_nonneg.mpr (by exact_mod_cast hi)
  rw [bump_on_closed_cell σ h₁ h₂, mul_left_comm (k : ℝ), mul_left_comm (k : ℝ),
    mul_min_of_nonneg _ _ hk'.le, hx, hx']

private theorem grid_bump_step (σ : Signs) (δ : ℝ) (hk : 0 < k)
    (hg : TentGrid k h) (hj : j < h) (b : ℕ) (hi : i < 2 * tentHalf k j) :
    (k : ℝ) * (δ * bump σ j (↑(b * (2 * tentHalf k j) + i + 1 : ℕ) / k) -
      δ * bump σ j (↑(b * (2 * tentHalf k j) + i : ℕ) / k)) =
      tentSlope δ (σ j) (tentHalf k j) (b * (2 * tentHalf k j) + i) := by
  rw [mul_sub, mul_left_comm (k : ℝ) δ, mul_left_comm (k : ℝ) δ, Nat.add_assoc,
    grid_bump σ hk hg hj b hi, grid_bump σ hk hg hj b hi.le, Nat.cast_succ]
  rcases lt_or_ge i (tentHalf k j) with h₁ | h₁
  · have h₂ : (i : ℝ) + 1 ≤ tentHalf k j := by exact_mod_cast h₁
    rw [min_eq_left (by linarith), min_eq_left (by linarith), tentSlope_first _ _ _ h₁]
    unfold tentRise
    split <;> ring
  · have h₂ : (tentHalf k j : ℝ) ≤ i := by exact_mod_cast h₁
    have he : tentSlope δ (σ j) (tentHalf k j) (b * (2 * tentHalf k j) + i) =
        -tentRise δ (σ j) b := by
      convert tentSlope_second δ (σ j) b
        (show i - tentHalf k j < tentHalf k j by omega) using 2
      omega
    rw [min_eq_right (by linarith), min_eq_right (by linarith), he]
    unfold tentRise
    split <;> ring

/-- The slope formula holds on every grid step, even for the last step of a block. -/
theorem bump_grid_slope (σ : Signs) (δ : ℝ) (hk : 0 < k)
    (hg : TentGrid k h) (hj : j < h) (i : ℕ) :
    (k : ℝ) * (δ * bump σ j (↑(i + 1 : ℕ) / k) - δ * bump σ j (i / (k : ℝ))) =
      tentSlope δ (σ j) (tentHalf k j) i := by
  have ha : 0 < 2 * tentHalf k j := Nat.pos_of_dvd_of_pos (hg.partition hj) hk
  have he := grid_bump_step σ δ hk hg hj (i / (2 * tentHalf k j)) (Nat.mod_lt i ha)
  rwa [Nat.div_add_mod'] at he

theorem profile_grid_slope (σ : Signs) (δ : ℝ) (hk : 0 < k)
    (hg : TentGrid k h) (i : ℕ) :
    (k : ℝ) * (profile σ δ h (↑(i + 1 : ℕ) / k) - profile σ δ h (i / (k : ℝ))) + 1 =
      tentDeviation k h δ σ i := by
  induction h with
  | zero =>
    simp only [profile, tentDeviation, range_zero, sum_empty, Nat.cast_succ]
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    field_simp
    ring
  | succ h ih =>
    have hg' : TentGrid k h := fun j hj => hg j (by omega)
    have he : tentDeviation k (h + 1) δ σ i =
        tentDeviation k h δ σ i + tentSlope δ (σ h) (tentHalf k h) i := sum_range_succ _ _
    rw [profile, profile, he, ← ih hg', ← bump_grid_slope σ δ hk hg (Nat.lt_succ_self h)]
    ring

/-- Discrete form of the integral of |r' + 1|² from the lower-bound construction. -/
theorem profile_grid_energy (σ : Signs) (δ : ℝ) (hk : 0 < k) (hg : TentGrid k h) :
    (∑ i ∈ range k, ((k : ℝ) * (profile σ δ h (↑(i + 1 : ℕ) / k) -
      profile σ δ h (i / (k : ℝ))) + 1) ^ 2) / k = 4 * δ ^ 2 * h := by
  simp_rw [profile_grid_slope σ δ hk hg]
  rw [tentDeviation_energy hg, mul_div_cancel_left₀ _ (by positivity)]

/-- Ideal density assigned to the child on the interval [i/k, (i+1)/k].
For D = m/w and a = w/k this is (m/a) times the drop in the profile. -/
noncomputable def childDensity (σ : Signs) (δ D : ℝ) (h k i : ℕ) : ℝ :=
  D * k * (profile σ δ h (i / (k : ℝ)) - profile σ δ h (↑(i + 1 : ℕ) / k))

theorem childDensity_sub (σ : Signs) (δ D : ℝ) (hk : 0 < k) (hg : TentGrid k h) (i : ℕ) :
    childDensity σ δ D h k i - D = -D * tentDeviation k h δ σ i := by
  rw [← profile_grid_slope σ δ hk hg]
  unfold childDensity
  ring

theorem childDensity_mean (σ : Signs) (δ D : ℝ) (hk : 0 < k) (hg : TentGrid k h) :
    (∑ i ∈ range k, childDensity σ δ D h k i) / k = D := by
  have he := sum_congr (s₁ := range k) rfl (fun i _ => childDensity_sub σ δ D hk hg i)
  rw [sum_sub_distrib, ← mul_sum, tentDeviation_sum hg, mul_zero,
    sum_const, card_range, nsmul_eq_mul] at he
  rw [sub_eq_zero.mp he, mul_div_cancel_left₀ _ (by positivity)]

/-- Exact mean squared displacement in child density due to the profile. -/
theorem childDensity_energy (σ : Signs) (δ D : ℝ) (hk : 0 < k) (hg : TentGrid k h) :
    (∑ i ∈ range k, (childDensity σ δ D h k i - D) ^ 2) / k = 4 * D ^ 2 * δ ^ 2 * h := by
  simp_rw [childDensity_sub σ δ D hk hg, mul_pow]
  rw [← mul_sum, tentDeviation_energy hg]
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  field_simp

end KiwiLean.P5a.Query
