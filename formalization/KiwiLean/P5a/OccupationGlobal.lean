module

public import KiwiLean.P5a.Occupation

/-!
# Occupation with a free choice of spatial root

The supremum over translates is measurable. For a path staying in a bounded
interval, the reciprocal clock tail localizes the optimizing root to an
explicit finite set.
-/

@[expose] public section
namespace KiwiLean.P5a
open Finset MeasureTheory

variable {K : ℝ → ℝ} {S : ℕ → ℝ} {n H : ℕ} {r : ℤ}

/-- The score with the spatial root chosen after observing the path. -/
noncomputable def maxOccupation (K : ℝ → ℝ) (S : ℕ → ℝ) (n H : ℕ) : ℝ :=
  ⨆ r : ℤ, occupation K S n r H

theorem occupation_le_maxOccupation {C : ℝ} (hC : ∀ x, K x ≤ C) (hH : 0 < H)
    (S : ℕ → ℝ) (n : ℕ) (r : ℤ) :
    occupation K S n r H ≤ maxOccupation K S n H := by
  apply le_ciSup (f := fun r => occupation K S n r H) _ r
  refine ⟨n * C, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact occupation_le hC S n i hH

theorem maxOccupation_le {C : ℝ} (hC : ∀ x, K x ≤ C) (hH : 0 < H)
    (S : ℕ → ℝ) (n : ℕ) : maxOccupation K S n H ≤ n * C :=
  ciSup_le fun r => occupation_le hC S n r hH

theorem maxOccupation_nonneg (hK : ∀ x, 0 ≤ K x) (hH : 0 < H)
    (S : ℕ → ℝ) (n : ℕ) : 0 ≤ maxOccupation K S n H :=
  Real.iSup_nonneg fun r => occupation_nonneg hK S n r hH

theorem occupation_sub_le (hK : LipschitzWith 2 K) (hH : 0 < H)
    (S T : ℕ → ℝ) (n : ℕ) (r : ℤ) :
    occupation K S n r H - occupation K T n r H ≤ ∑ t ∈ range n, 2 * |S t - T t| := by
  obtain ⟨z, hz, he⟩ := occupation_attained K S n r hH
  rw [he]
  apply le_trans (sub_le_sub_left (scheduleScore_le_occupation K T n hz) _)
  unfold scheduleScore
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro t _
  have h (i : ℤ) : K (S t - i) - K (T t - i) ≤ 2 * |S t - T t| := by
    apply (le_abs_self _).trans
    simpa [Real.dist_eq] using hK.dist_le_mul (S t - i) (T t - i)
  unfold cellClock
  linarith only [h (z t), h (z t + 1)]

theorem continuous_occupation (hK : LipschitzWith 2 K) (hH : 0 < H) (n : ℕ) (r : ℤ) :
    Continuous (fun S => occupation K S n r H) := by
  apply continuous_iff_continuousAt.mpr
  intro S
  apply tendsto_iff_dist_tendsto_zero.mpr
  let g (T : ℕ → ℝ) := ∑ t ∈ range n, 2 * |T t - S t|
  have hg : Continuous g := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (((continuous_apply i).sub continuous_const).abs)
  have hg0 : g S = 0 := by simp [g]
  refine squeeze_zero (fun _ => dist_nonneg) (g := g) ?_ (hg0 ▸ hg.continuousAt)
  intro T
  rw [Real.dist_eq]
  refine abs_sub_le_iff.mpr ⟨occupation_sub_le hK hH T S n r, ?_⟩
  simpa only [g, abs_sub_comm] using occupation_sub_le hK hH S T n r

theorem measurable_maxOccupation (hK : LipschitzWith 2 K) (hH : 0 < H) (n : ℕ) :
    Measurable (fun S => maxOccupation K S n H) :=
  Measurable.iSup fun r => (continuous_occupation hK hH n r).measurable

theorem integrable_maxOccupation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : Ω → ℕ → ℝ} (hY : Measurable Y)
    (hK : LipschitzWith 2 K) (hnn : ∀ x, 0 ≤ K x) {C : ℝ} (hC : ∀ x, K x ≤ C)
    (hH : 0 < H) (n : ℕ) :
    Integrable (fun ω => maxOccupation K (Y ω) n H) μ := by
  apply Integrable.of_bound ((measurable_maxOccupation hK hH n).comp hY).aestronglyMeasurable
    (n * C)
  apply ae_of_all
  intro ω
  change ‖maxOccupation K (Y ω) n H‖ ≤ n * C
  rw [Real.norm_eq_abs, abs_of_nonneg (maxOccupation_nonneg hnn hH _ _)]
  exact maxOccupation_le hC hH _ _

theorem lis_le_maxOccupation (hK : ∀ x, 0 ≤ K x) {C : ℝ} (hC : ∀ x, K x ≤ C)
    (hpos : ∀ x : ℝ, |x| ≤ 2 → 1 ≤ K x) (hH : 0 < H) {x : ℕ → ℝ}
    {c A : ℝ} (hc : 0 < c) (hA : 2 * A + 1 ≤ H)
    (hS : ∀ t < n, |c * walk x t| ≤ A) :
    (lis n x : ℝ) ≤ maxOccupation K (fun t => c * walk x t) n H := by
  apply le_trans _ (occupation_le_maxOccupation hC hH _ _ ⌊-A⌋)
  apply lis_le_scaled_occupation hK hpos hH hc
  intro t ht
  have h := abs_le.mp (hS t ht)
  exact ⟨(Int.floor_le _).trans h.1, by linarith [Int.sub_one_lt_floor (-A)]⟩

private theorem occupation_le_one_of_far {A R M : ℝ} {N : ℕ}
    (htail : ∀ x, |x| * K x ≤ M) (hH : 0 < H)
    (hS : ∀ t < n, |S t| ≤ A) (hR : 0 < R) (hM : n * M ≤ R)
    (hN : A + R + H ≤ N) (hr : r ∉ Icc (-(N : ℤ)) N) :
    occupation K S n r H ≤ 1 := by
  obtain ⟨z, hz, he⟩ := occupation_attained K S n r hH
  rw [he]
  apply le_of_mul_le_mul_left _ hR
  unfold scheduleScore
  rw [mul_sum, mul_one]
  refine le_trans (b := ∑ _t ∈ range n, M) (sum_le_sum ?_) (by simpa using hM)
  intro t ht
  have hA := abs_le.mp (hS t (mem_range.mp ht))
  have hdist (i : ℤ) (hi : r ≤ i) (hi' : i ≤ r + H) : R ≤ |S t - i| := by
    have hl : (r : ℝ) ≤ i := Int.cast_le.mpr hi
    have hu : (i : ℝ) ≤ (r : ℝ) + H := by exact_mod_cast hi'
    have h : r < -(N : ℤ) ∨ (N : ℤ) < r := by
      rw [mem_Icc] at hr
      omega
    rcases h with h | h
    · have hr' : (r : ℝ) < -(N : ℝ) := by exact_mod_cast h
      linarith only [hN, hr', hu, hA.1, le_abs_self (S t - i)]
    · have hr' : (N : ℝ) < r := by exact_mod_cast h
      linarith only [hN, hr', hl, hA.2, neg_le_abs (S t - i), Nat.cast_nonneg (α := ℝ) H]
  have hK (i : ℤ) (hi : r ≤ i) (hi' : i ≤ r + H) : R * K (S t - i) ≤ M := by
    rcases le_total 0 (K (S t - i)) with hp | hp
    · exact (mul_le_mul_of_nonneg_right (hdist i hi hi') hp).trans (htail _)
    · have hM' := htail 0
      rw [abs_zero, zero_mul] at hM'
      exact (mul_nonpos_of_nonneg_of_nonpos hR.le hp).trans hM'
  have h := mem_Ico.mp (hz.2 t)
  unfold cellClock
  linarith only [hK (z t) h.1 h.2.le, hK (z t + 1) (by omega) (by omega)]

/-- Localization by the reciprocal clock tail. A root failing the cutoff
scores at most one, already attained or exceeded by matching time zero. -/
theorem maxOccupation_localized {A R M : ℝ} {N : ℕ}
    (hn : 0 < n) (hnn : ∀ x, 0 ≤ K x) (hpos : ∀ x : ℝ, |x| ≤ 2 → 1 ≤ K x)
    (htail : ∀ x, |x| * K x ≤ M) (hH : 0 < H)
    (hS : ∀ t < n, |S t| ≤ A) (hR : 0 < R) (hM : n * M ≤ R)
    (hN : A + R + H ≤ N) :
    ∃ r ∈ Icc (-(N : ℤ)) N, ∃ z, IsSchedule r H z ∧
      maxOccupation K S n H = scheduleScore K S n z := by
  let j := ⌊S 0⌋
  have hA := abs_le.mp (hS 0 hn)
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H from hH)
  have hj : j ∈ Icc (-(N : ℤ)) N := by
    rw [mem_Icc]
    constructor
    · rw [Int.le_floor]
      push_cast
      linarith
    · exact Int.cast_le (R := ℝ) |>.mp (by
        unfold j
        push_cast
        linarith [Int.floor_le (S 0)])
  obtain ⟨r, hr, hmax⟩ := exists_max_image _ (fun i => occupation K S n i H) ⟨j, hj⟩
  have hone : 1 ≤ occupation K S n r H := by
    apply le_trans _ (hmax j hj)
    have h := card_le_occupation hnn hpos hH (s := {0}) (r := j) (S := S)
      (singleton_subset_iff.mpr (mem_range.mpr hn))
      (by intro i hi k hk _; simp at hi hk; rw [hi, hk])
      (by
        intro t ht
        rw [mem_singleton.mp ht]
        exact ⟨Int.floor_le _, by unfold j; linarith [Int.lt_floor_add_one (S 0)]⟩)
    simpa using h
  have hbound : ∀ i, occupation K S n i H ≤ occupation K S n r H := by
    intro i
    by_cases hi : i ∈ Icc (-(N : ℤ)) N
    · exact hmax i hi
    · exact (occupation_le_one_of_far htail hH hS hR hM hN hi).trans hone
  obtain ⟨z, hz, he⟩ := occupation_attained K S n r hH
  refine ⟨r, hr, z, hz, ?_⟩
  rw [← he]
  exact (IsGreatest.csSup_eq ⟨⟨r, rfl⟩, by rintro _ ⟨i, rfl⟩; exact hbound i⟩ :
    sSup (Set.range (fun i => occupation K S n i H)) = _)

end KiwiLean.P5a
