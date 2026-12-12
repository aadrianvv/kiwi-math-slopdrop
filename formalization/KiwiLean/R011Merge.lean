import KiwiLean.R011Ratios

namespace KiwiLean.R011

/-- The extra allowance at six coordinates covers two three-bit tests. -/
theorem exposure_le_f (u : ℕ) : exposureDensity u ≤ f u := by
  by_cases h : u = 6
  · subst u
    decide +kernel
  · simp [f, h]

theorem f_nonneg (u : ℕ) : 0 ≤ f u := by
  apply le_trans _ (exposure_le_f u)
  unfold exposureDensity
  positivity

private theorem next_merge {i j : ℕ} (h : 2 * c i * c j ≤ c (i+j)) :
    2 * c i * c (j+1) ≤ c (i+(j+1)) := by
  rw [← Nat.add_assoc, c_succ j, c_succ (i+j), ← mul_assoc]
  apply mul_le_mul h _ (by positivity) (c_pos _).le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℚ) i]

/-- Increasing either index only improves the comparison, by log-convexity. -/
private theorem merge_c {i j : ℕ} (hi : 3 ≤ i) (hj : 2 ≤ j) :
    2 * c i * c j ≤ c (i+j) := by
  induction j, hj using Nat.le_induction with
  | succ j _ ih => exact next_merge ih
  | base =>
    rw [mul_right_comm, Nat.add_comm]
    induction i, hi using Nat.le_induction with
    | base => decide +kernel
    | succ i _ ih => exact next_merge ih

/-- For the exceptional even length six, rounding down to the index for
length five is harmless when the other length is not six. -/
private def idx (j : ℕ) : ℕ := if j = 6 then 3 else (j+2)/2

private theorem f_le_index (j : ℕ) : f j ≤ 2 * c (idx j) := by
  by_cases h : j = 6
  · subst j
    decide +kernel
  · simp only [f, idx, ite_eq_right h, exposureDensity_eq, c, le_refl]

private theorem merge_ordered {u v : ℕ} (hu : 4 ≤ u) (hv : 2 ≤ v)
    (ne : u ≠ 6 ∨ v ≠ 6) : f u * f v ≤ f (u+v) := by
  have hi : 3 ≤ idx u := by unfold idx; split <;> omega
  have hj : 2 ≤ idx v := by unfold idx; split <;> omega
  have hab : (u+v+2)/2 ≤ idx u + idx v := by
    unfold idx
    split <;> split <;> omega
  calc
    _ ≤ (2 * c (idx u)) * (2 * c (idx v)) :=
      mul_le_mul (f_le_index u) (f_le_index v) (f_nonneg v)
        (mul_nonneg (by decide) (c_pos _).le)
    _ = 2 * (2 * c (idx u) * c (idx v)) := by ring
    _ ≤ 2 * c ((u+v+2)/2) :=
      mul_le_mul_of_nonneg_left ((merge_c hi hj).trans (c_antitone hab)) (by decide)
    _ = exposureDensity (u+v) := (exposureDensity_eq _).symm
    _ ≤ _ := exposure_le_f _

/-- Consolidating blocks of length at least two bounds the full exposure cost. -/
theorem f_merge {u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) : f u * f v ≤ f (u+v) := by
  by_cases h : u = 6 ∧ v = 6
  · obtain ⟨rfl,rfl⟩ := h
    decide +kernel
  by_cases ha : 4 ≤ u
  · exact merge_ordered ha hv (by omega)
  by_cases hb : 4 ≤ v
  · rw [mul_comm, Nat.add_comm]
    exact merge_ordered hb hu (by omega)
  interval_cases u <;> interval_cases v <;> decide +kernel

theorem f_half {u : ℕ} (hu : 2 ≤ u) : f u / 2 ≤ f (u+1) := by
  by_cases h : u = 6
  · subst u
    decide +kernel
  have he : f u / 2 = c ((u+2)/2) := by
    rw [f, ite_eq_right h, exposureDensity_eq]
    unfold c
    ring
  have half (j : ℕ) : c j ≤ 2 * c (j+1) := by
    rw [c_succ, mul_left_comm]
    have := c_pos j
    apply le_mul_of_one_le_right this.le
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℚ) j]
  rw [he]
  refine (half _).trans (le_trans ?_ (exposure_le_f _))
  rw [exposureDensity_eq]
  exact mul_le_mul_of_nonneg_left (c_antitone (by omega)) (by decide)

#print axioms f_merge
#print axioms f_half
#print axioms exposure_le_f
#print axioms f_nonneg

end KiwiLean.R011
