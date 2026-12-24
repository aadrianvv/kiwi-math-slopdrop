module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Survival profiles for nested queries

A transcript supplies a sign in each grid interval at each scale. All estimates
hold for every transcript, so the signs may be chosen adaptively.
-/

@[expose] public section

namespace KiwiLean.P5a.Query

noncomputable section

/-- `σ j i = true` records a positive sum in interval `i` of round `j`. -/
abbrev Signs := ℕ → ℕ → Bool

def width (j : ℕ) : ℝ := (1 / 16 : ℝ)^j

def cell (j : ℕ) (x : ℝ) : ℕ := ⌊x / width j⌋₊

def left (j i : ℕ) : ℝ := i * width j

def middle (j i : ℕ) (x : ℝ) : Prop :=
  left j i + width j / 4 ≤ x ∧ x ≤ left j i + 3 * width j / 4

/-- The triangle of height `width j` on the grid cell that contains `x`. -/
def tent (j : ℕ) (x : ℝ) : ℝ :=
  2 * min (x - left j (cell j x)) (left j (cell j x) + width j - x)

def bump (σ : Signs) (j : ℕ) (x : ℝ) : ℝ :=
  if σ j (cell j x) then tent j x else -tent j x

/-- Profile just before the queries of round `h`. -/
def profile (σ : Signs) (δ : ℝ) : ℕ → ℝ → ℝ
  | 0, x => 1 - x
  | h + 1, x => profile σ δ h x + δ * bump σ h x

end

variable {σ : Signs} {j i h : ℕ} {x y δ : ℝ}

theorem width_pos (j : ℕ) : 0 < width j := by unfold width; positivity

theorem width_succ (j : ℕ) : width (j + 1) = width j / 16 := by
  unfold width
  rw [pow_succ]
  ring

theorem width_later (hj : j < h) : width h ≤ width j / 16 := by
  rw [← width_succ]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hj

theorem width_grid (j : ℕ) : (↑(16^j : ℕ) : ℝ) * width j = 1 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, width, ← mul_pow]
  norm_num

theorem left_nonneg (j i : ℕ) : 0 ≤ left j i :=
  mul_nonneg (Nat.cast_nonneg _) (width_pos j).le

theorem cell_bounds (j : ℕ) (hx : 0 ≤ x) :
    left j (cell j x) ≤ x ∧ x < left j (cell j x) + width j := by
  have hw := width_pos j
  refine ⟨(le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg hx hw.le)), ?_⟩
  have h := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (x / width j))
  simpa only [left, cell, add_mul, one_mul] using h

theorem middle.nonneg (hm : middle j i x) : 0 ≤ x :=
  (add_nonneg (left_nonneg j i) (div_nonneg (width_pos j).le (by norm_num))).trans hm.1

theorem middle.cell_eq (hm : middle j i x) : cell j x = i := by
  have hw := width_pos j
  apply (Nat.floor_eq_iff (div_nonneg hm.nonneg hw.le)).mpr
  rw [le_div_iff₀ hw, div_lt_iff₀ hw]
  unfold middle left at hm
  constructor <;> linarith

theorem middle.upper (hm : middle j i x) (hi : i < 16^j) : x + width j / 4 ≤ 1 := by
  have hi' : (i : ℝ) + 1 ≤ ↑(16^j : ℕ) := by exact_mod_cast hi
  have h := mul_le_mul_of_nonneg_right hi' (width_pos j).le
  rw [width_grid] at h
  unfold middle left at hm
  linarith

theorem middle.tent_ge (hm : middle j i x) : width j / 2 ≤ tent j x := by
  rw [tent, hm.cell_eq]
  have h : width j / 4 ≤ min (x - left j i) (left j i + width j - x) :=
    le_min (by linarith [hm.1]) (by linarith [hm.2])
  linarith only [h]

theorem tent_bounds (j : ℕ) (hx : 0 ≤ x) :
    0 ≤ tent j x ∧ tent j x ≤ 2 * (x - left j (cell j x)) ∧
      tent j x ≤ 2 * (left j (cell j x) + width j - x) := by
  obtain ⟨h₁, h₂⟩ := cell_bounds j hx
  unfold tent
  refine ⟨mul_nonneg (by norm_num) (le_min (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂.le)),
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num),
    mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)⟩

theorem abs_bump (σ : Signs) (j : ℕ) (hx : 0 ≤ x) : |bump σ j x| = tent j x := by
  unfold bump
  split <;> simp only [abs_neg, abs_of_nonneg (tent_bounds j hx).1]

theorem abs_bump_le (σ : Signs) (j : ℕ) (hx : 0 ≤ x) : |bump σ j x| ≤ width j := by
  rw [abs_bump σ j hx]
  obtain ⟨_, h₁, h₂⟩ := tent_bounds j hx
  linarith

theorem bump_lipschitz (σ : Signs) (j : ℕ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    |bump σ j x - bump σ j y| ≤ 2 * (y - x) := by
  have hy := hx.trans hxy
  have hcell : cell j x ≤ cell j y :=
    Nat.floor_mono (div_le_div_of_nonneg_right hxy (width_pos j).le)
  rcases hcell.eq_or_lt with he | hlt
  · have he' : |tent j x - tent j y| ≤ 2 * (y - x) := by
      rw [tent, tent, he, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply le_trans (abs_min_sub_min_le_max _ _ _ _)
      apply max_le <;> rw [abs_le] <;> constructor <;> linarith
    unfold bump
    rw [he]
    split
    · exact he'
    · rwa [neg_sub_neg, abs_sub_comm]
  · have hsep : left j (cell j x) + width j ≤ left j (cell j y) := by
      have hcast : (cell j x : ℝ) + 1 ≤ cell j y := by exact_mod_cast hlt
      simpa only [left, add_mul, one_mul] using
        mul_le_mul_of_nonneg_right hcast (width_pos j).le
    refine le_trans (abs_sub _ _) ?_
    rw [abs_bump σ j hx, abs_bump σ j hy]
    linarith only [hsep, (tent_bounds j hx).2.2, (tent_bounds j hy).2.1]

/-- The value at a point uses only earlier signs on that point's ancestor cells. -/
theorem profile_congr {τ : Signs} (he : ∀ j < h, σ j (cell j x) = τ j (cell j x)) :
    profile σ δ h x = profile τ δ h x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [profile, profile, ih (fun j hj => he j (Nat.lt_succ_of_lt hj)), bump, bump,
      he h (Nat.lt_succ_self _)]

theorem profile_one (σ : Signs) (δ : ℝ) (h : ℕ) : profile σ δ h 1 = 0 := by
  induction h with
  | zero => simp [profile]
  | succ h ih =>
    have hc : cell h 1 = 16^h := by
      rw [cell, ← (eq_div_iff (width_pos h).ne').mpr (width_grid h), Nat.floor_natCast]
    have ht : tent h 1 = 0 := by
      rw [tent, hc, left, width_grid]
      simp [min_eq_left (width_pos h).le]
    simp [profile, ih, bump, ht]

/-- Secant form of the derivative bound, including points across grid edges. -/
theorem profile_slope (σ : Signs) (h : ℕ) (hd : 0 ≤ δ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    |profile σ δ h x - profile σ δ h y - (y - x)| ≤ 2 * δ * h * (y - x) := by
  induction h with
  | zero =>
    rw [profile, profile, show 1 - x - (1 - y) - (y - x) = 0 by ring]
    simp
  | succ h ih =>
    rw [profile, profile, Nat.cast_succ, show profile σ δ h x + δ * bump σ h x -
        (profile σ δ h y + δ * bump σ h y) - (y - x) =
        (profile σ δ h x - profile σ δ h y - (y - x)) +
        δ * (bump σ h x - bump σ h y) by ring]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_of_nonneg hd]
    linarith only [ih, mul_le_mul_of_nonneg_left (bump_lipschitz σ h hx hxy) hd]

theorem profile_step (σ : Signs) (hd : 0 ≤ δ) (hs : 2 * δ * h ≤ 1 / 2)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y - x) / 2 ≤ profile σ δ h x - profile σ δ h y ∧
      profile σ δ h x - profile σ δ h y ≤ 3 * (y - x) / 2 := by
  have h₁ := abs_le.mp (profile_slope σ h hd hx hxy)
  have h₂ := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hxy)
  constructor <;> linarith

theorem profile_bounds (σ : Signs) (hd : 0 ≤ δ) (hs : 2 * δ * h ≤ 1 / 2)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (1 - x) / 2 ≤ profile σ δ h x ∧ profile σ δ h x ≤ 3 * (1 - x) / 2 := by
  simpa only [profile_one, sub_zero] using profile_step σ hd hs hx hx'

/-- Telescoping the geometric tail keeps the full finite-length remainder. -/
theorem profile_tail (σ : Signs) (hd : 0 ≤ δ) (hx : 0 ≤ x) (hj : j ≤ h) :
    |profile σ δ h x - profile σ δ j x| ≤ 16 / 15 * δ * (width j - width h) := by
  induction h, hj using Nat.le_induction with
  | base => simp
  | succ h _ ih =>
    refine (abs_sub_le _ (profile σ δ h x) _).trans ?_
    rw [profile, add_sub_cancel_left, abs_mul, abs_of_nonneg hd, width_succ]
    linarith only [ih, mul_le_mul_of_nonneg_left (abs_bump_le σ h hx) hd]

theorem profile_remainder (σ : Signs) (hd : 0 ≤ δ) (hx : 0 ≤ x) (hj : j < h) :
    |profile σ δ h x - profile σ δ (j + 1) x| ≤ δ * width j / 15 := by
  have ht := profile_tail σ hd hx (show j+1 ≤ h from hj)
  rw [width_succ] at ht
  linarith only [ht, mul_nonneg hd (width_pos h).le]

/-- On the middle half, the first tent dominates all subsequent tents. -/
theorem middle.separation (hm : middle j i x) (σ : Signs) (hd : 0 ≤ δ) (hj : j < h) :
    let gap := (1 / 2 - 1 / 15) * δ * width j
    if σ j i then gap ≤ profile σ δ h x - profile σ δ j x
    else gap ≤ profile σ δ j x - profile σ δ h x := by
  have ht := abs_le.mp (profile_remainder σ hd hm.nonneg hj)
  rw [profile, bump, hm.cell_eq] at ht
  have hmin := mul_le_mul_of_nonneg_left hm.tent_ge hd
  dsimp only
  split <;> rename_i he <;> simp [he] at ht <;> linarith

end KiwiLean.P5a.Query
