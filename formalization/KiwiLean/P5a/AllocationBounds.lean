module
public import KiwiLean.P5a.Split

/-! The chosen recursion on a successful split agrees with the untruncated
floor allocation. -/
@[expose] public section
namespace KiwiLean.P5a.Query.Window

variable {k m h i : ℕ} {δ u : ℝ} (w : Window k m h δ) {x : Grid → ℕ}

theorem curve_zero (x : Grid → ℕ) : w.curve x 0 = 1 := by
  suffices ∀ j, profile (w.chosen x) δ j 0 = 1 by
    simpa only [curve, sampledSurvival, Nat.cast_zero, zero_div] using this h
  intro j
  induction j with
  | zero => simp [profile]
  | succ j ih =>
    simp [profile, ih, bump, tent, left, cell, min_eq_left (width_pos j).le]

theorem curve_end (x : Grid → ℕ) : w.curve x k = 0 := by
  have hk : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr w.pos).ne'
  simp [curve, sampledSurvival, div_self hk, profile_one]

theorem count_le (hg : w.good u x) (hu : u ≤ m) (hi : i < k) : w.count u x i ≤ 2*m := by
  have hr : w.curve x i ≤ w.curve x 0 :=
    (query_survival_grid (w.chosen x) w.amplitude.le w.slope k).anti _ _ (Nat.zero_le i) hi
  rw [w.curve_zero] at hr
  have hc : (w.count u x i : ℝ) ≤ 2 * m := by
    linarith [abs_le.mp (hg i hi), mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) m)]
  exact_mod_cast hc

theorem reserve_eq (hg : w.good u x) (hu : u ≤ m) (hi : i < k) :
    w.reserve u x i = reserved (w.chosen x) δ h (i / (k : ℝ)) (↑(i + 1 : ℕ) / k)
      (w.count u x i) := by
  have hs : SurvivalGrid k (w.curve x) :=
    query_survival_grid (w.chosen x) w.amplitude.le w.slope k
  exact (stoppedPrefix_eq hs (w.curve_zero x) (w.curve_end x) hu hi (hg i hi)).1

theorem reserve_le (hg : w.good u x) (hu : u ≤ m) (hi : i < k) :
    w.reserve u x i ≤ w.count u x i := by
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr w.pos
  rw [w.reserve_eq hg hu hi]
  exact reserved_le _ _ w.amplitude.le w.slope (by positivity)
    ((div_lt_div_iff_of_pos_right hk).mpr (by simp)) ((div_le_one hk).mpr (by exact_mod_cast hi))

theorem count_end (u : ℝ) (x : Grid → ℕ) : w.count u x k = 0 := by
  cases k with
  | zero => exact False.elim ((Nat.lt_irrefl 0) w.pos)
  | succ i =>
    have hp (N : ℕ) : (stoppedPrefix m (w.curve x) u i N).val = 0 := by
      unfold stoppedPrefix
      split <;> simp [w.curve_end x]
    rw [count, stoppedCount, reservedGeneration]
    simp [hp]

end KiwiLean.P5a.Query.Window
