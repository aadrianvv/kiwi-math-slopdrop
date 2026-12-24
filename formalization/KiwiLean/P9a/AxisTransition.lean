import KiwiLean.P9a.AxisCover

/-! A dyadic scale with both efficient covering and a short dual normal. -/
namespace KiwiLean.P9a.Geometry
noncomputable section

def grain (R : ℝ) (i : ℕ) : ℝ := R / 2^i

def aspect (D R s : ℝ) : ℝ := D * s / R

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} {n : E} {D R H : ℝ}

def Ready (L : Submodule ℤ E) (n : E) (D R H s : ℝ) : Prop :=
  ¬AxisShort L n (aspect D R s) s H ∧ AxisShort L n (aspect D R s) s (4*H)

theorem grain_pos (hR : 0 < R) (i : ℕ) : 0 < grain R i := by
  unfold grain
  positivity

theorem grain_le (hR : 0 < R) (i : ℕ) : grain R i ≤ R :=
  div_le_self hR.le (one_le_pow₀ (by norm_num))

theorem grain_succ (R : ℝ) (i : ℕ) : grain R (i+1) = grain R i / 2 := by
  rw [grain, grain, pow_succ, div_div]

theorem aspect_bound (hD : 1 ≤ D) (hR : 0 < R) {s : ℝ} (hs : 0 < s) (h : s ≤ R) :
    0 < aspect D R s ∧ aspect D R s ≤ D := by
  unfold aspect
  exact ⟨by positivity, (div_le_iff₀ hR).mpr (mul_le_mul_of_nonneg_left h (by positivity))⟩

private theorem transition {P : ℕ → Prop} (h : ¬P 0) (k : ℕ) (hk : P k) :
    ∃ i, ¬P i ∧ P (i+1) := by
  induction k with
  | zero => exact (h hk).elim
  | succ k ih =>
    by_cases h' : P k
    · exact ih h'
    exact ⟨k, h', hk⟩

theorem axis_transition (hn : ‖n‖ = 1) (hD : 1 ≤ D) (hR : 0 < R) (hH : 0 < H)
    {B : ℝ} (ht : ShortDual L B) (h : ¬ShortDual L (H/R)) :
    ∃ i, Ready L n D R H (grain R i) := by
  let P := fun i ↦ AxisShort L n (aspect D R (grain R i)) (grain R i) H
  have h0 : ¬P 0 := by
    have hg : grain R 0 = R := by simp [grain]
    have ha : aspect D R R = D := by unfold aspect; field_simp
    rintro ⟨w, hw, hb, hi⟩
    rw [hg, ha] at hb
    exact h ⟨w, hw, (stretch_large hn hD w).trans
      ((le_div_iff₀ hR).mpr (by rwa [mul_comm])), hi⟩
  obtain ⟨w, hw, _, hi⟩ := ht
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R * (D * ‖w‖) / H) (by norm_num : (1:ℝ) < 2)
  have hp : P k := by
    refine ⟨w, hw, ?_, hi⟩
    obtain ⟨ha, ha'⟩ := aspect_bound hD hR (grain_pos hR k) (grain_le hR k)
    refine (mul_le_mul_of_nonneg_left (stretch_bound hn hD
      ((abs_of_pos ha).trans_le ha') w) (grain_pos hR k).le).trans ?_
    unfold grain
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (2:ℝ)^k)]
    exact ((div_lt_iff₀ hH).mp hk).le.trans_eq (mul_comm _ _)
  obtain ⟨i, hn', w', hw', hb, hi'⟩ := transition h0 k hp
  refine ⟨i, hn', w', hw', ?_, hi'⟩
  rw [grain_succ] at hb
  rw [show aspect D R (grain R i) = 2 * aspect D R (grain R i / 2) by unfold aspect; ring]
  refine (mul_le_mul_of_nonneg_left (stretch_double hn _ _) (grain_pos hR i).le).trans ?_
  linarith only [hb]

#print axioms axis_transition
end
end KiwiLean.P9a.Geometry
