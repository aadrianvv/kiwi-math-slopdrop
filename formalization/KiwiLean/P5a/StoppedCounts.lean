module

public import KiwiLean.P5a.StoppedProfile

/-!
# Stopped forest counts

Run the actual floor-and-reserve recursion on rows of 2m trees. The successful
prefixes have enough trees, and the resulting count errors satisfy the hypotheses
of the two profile deviation bounds.
-/

@[expose] public section

namespace KiwiLean.P5a

open Finset MeasureTheory Real

variable {Ω : Type*} {M : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ M} {a m k : ℕ} {R : ℕ → Ω → Fin (2*m) → ℕ}
    {r : ℕ → ℝ} {u : ℝ}

/-- Size of the next generation of the reserved forest. -/
def reservedGeneration (b : Fin (2*m+1)) (x : Fin (2*m) → ℕ) : ℕ :=
  ∑ i : Fin (2*m) with i.val < b.val, x i

theorem reservedGeneration_eq (b : Fin (2*m+1)) (x : Fin (2*m) → ℕ) :
    (reservedGeneration b x : ℝ) = (b.val : ℝ) + rowNoise b x := by
  have hcard : #{i : Fin (2*m) | i.val < b.val} = b.val := by
    by_cases hb : b.val < 2*m
    · have he : ({i : Fin (2*m) | i.val < b.val} : Finset _) = Iio (⟨b.val, hb⟩ : Fin (2*m)) := by
        ext i
        simp [Fin.lt_def]
      rw [he, Fin.card_Iio]
    · have hb' : b.val = 2*m := by omega
      rw [hb', filter_true_of_mem (fun i _ => i.isLt), card_fin]
  unfold reservedGeneration rowNoise
  rw [Nat.cast_sum, ← sum_filter, sum_sub_distrib, sum_const, nsmul_eq_mul, hcard]
  ring

/-- A failed test reserves zero trees, so all subsequent counts vanish.
The minimum clips the count to the available row, but is inactive before failure. -/
noncomputable def stoppedPrefix (m : ℕ) (r : ℕ → ℝ) (u : ℝ) (i N : ℕ) : Fin (2*m+1) :=
  if |(N : ℝ) - m * r i| ≤ u then
    ⟨min ⌊r (i+1) / r i * N⌋₊ (2*m), Nat.lt_succ_of_le (min_le_right _ _)⟩
  else 0

noncomputable def stoppedCount (R : ℕ → Ω → Fin (2*m) → ℕ) (r : ℕ → ℝ)
    (u : ℝ) : ℕ → Ω → ℕ
  | 0, _ => m
  | i+1, ω => reservedGeneration (stoppedPrefix m r u i (stoppedCount R r u i ω)) (R i ω)

noncomputable def stoppedReserved (R : ℕ → Ω → Fin (2*m) → ℕ) (r : ℕ → ℝ)
    (u : ℝ) (i : ℕ) (ω : Ω) : Fin (2*m+1) :=
  stoppedPrefix m r u i (stoppedCount R r u i ω)

noncomputable def stoppedError (R : ℕ → Ω → Fin (2*m) → ℕ) (r : ℕ → ℝ)
    (u : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  stoppedCount R r u i ω - m * r i

theorem measurable_stoppedCount (h : FreshForestRows μ ℱ a m R) (r : ℕ → ℝ) (u : ℝ)
    (i : ℕ) : Measurable[ℱ i] (stoppedCount R r u i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    have hp := (measurable_of_countable (stoppedPrefix m r u i)).comp ih
    have hm := (hp.mono (ℱ.mono (Nat.le_succ i)) le_rfl).prodMk (h.adapted i)
    exact (measurable_of_countable (fun z : Fin (2*m+1) × (Fin (2*m) → ℕ) =>
      reservedGeneration z.1 z.2)).comp hm

theorem stoppedPrefix_eq (hg : SurvivalGrid k r) (h₀ : r 0 = 1) (hend : r k = 0)
    (hu : u ≤ m) {i N : ℕ} (hi : i < k) (hok : |(N : ℝ) - m * r i| ≤ u) :
    (stoppedPrefix m r u i N).val = ⌊r (i+1) / r i * N⌋₊ ∧ 0 ≤ r (i+1) / r i * N := by
  have hp := hg.pos hi
  have hq : 0 ≤ r (i+1) ∧ r (i+1) ≤ r i := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with he | hl
    · rw [show i+1 = k from he, hend]
      exact ⟨le_rfl, hp.le⟩
    · exact ⟨(hg.pos hl).le, hg.anti _ _ (Nat.le_succ i) hl⟩
  have hN : N ≤ 2*m := by
    have hri := hg.anti _ _ (Nat.zero_le i) hi
    rw [h₀] at hri
    have hn : (N : ℝ) ≤ 2 * m := by
      linarith [abs_le.mp hok, mul_le_mul_of_nonneg_left hri (Nat.cast_nonneg (α := ℝ) m)]
    exact_mod_cast hn
  have hle : ⌊r (i+1) / r i * N⌋₊ ≤ N :=
    (Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg _)
      ((div_le_one hp).mpr hq.2))).trans_eq (Nat.floor_natCast _)
  rw [stoppedPrefix, ite_eq_left hok]
  exact ⟨min_eq_left (hle.trans hN), mul_nonneg (div_nonneg hq.1 hp.le) (Nat.cast_nonneg _)⟩

theorem stoppedCount_recurrence (h : FreshForestRows μ ℱ a m R)
    (hg : SurvivalGrid k r) (h₀ : r 0 = 1) (hend : r k = 0) (hu : u ≤ m) :
    StoppedRecurrence ℱ R (stoppedReserved R r u) (stoppedError R r u) r k u := by
  refine ⟨hg, fun i _ => (measurable_of_countable (stoppedPrefix m r u i)).comp
    (measurable_stoppedCount h r u i), fun ω => ?_, ?_⟩
  · simp [stoppedError, stoppedCount, h₀]
  intro i hi ω hok
  obtain ⟨he, hnn⟩ := stoppedPrefix_eq hg h₀ hend hu hi (hok i le_rfl)
  have hm : r (i+1) / r i * (m * r i) = (m : ℝ) * r (i+1) := by
    rw [mul_left_comm, div_mul_cancel₀ _ (hg.pos hi).ne']
  unfold stoppedError stoppedReserved
  rw [stoppedCount, reservedGeneration_eq, he, mul_sub, hm]
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (r (i+1) / r i * stoppedCount R r u i ω)],
    by linarith [Nat.floor_le hnn]⟩

/-- Sample the tent profile on the row grid. -/
noncomputable def sampledSurvival (σ : Query.Signs) (δ : ℝ) (h k i : ℕ) : ℝ :=
  Query.profile σ δ h (i / k)

private theorem profile_start (σ : Query.Signs) (δ : ℝ) (h : ℕ) :
    Query.profile σ δ h 0 = 1 := by
  induction h with
  | zero => simp [Query.profile]
  | succ h ih =>
    simp [Query.profile, ih, Query.bump, Query.tent, Query.left, Query.cell,
      min_eq_left (Query.width_pos h).le]

variable [IsProbabilityMeasure μ]

/-- First-failure estimate for the actual floor recursion, simultaneously over a
finite family of tent transcripts. The transcript can depend on the entire array. -/
theorem stopped_tent_failure (hf : FreshForestRows μ ℱ a m R) (ha : 1 ≤ a) (hm : 0 < m)
    {δ : ℝ} {h : ℕ} (hd : 0 ≤ δ) (hs : 2 * δ * h ≤ 1 / 2)
    (hk : 0 < k) (hu : 2 * (k : ℝ) ≤ u) (hum : u ≤ m) (P : Finset Query.Signs) :
    μ.real {ω | ∃ σ ∈ P, ∃ i < k, u < |stoppedError R (sampledSurvival σ δ h k) u i ω|} ≤
      k * (P.card * (2 * exp (-min ((u/2) ^ 2 / (m * a * k)) (u/2 / a) / 128))) := by
  have hrec (σ : Query.Signs) :
      StoppedRecurrence ℱ R (stoppedReserved R (sampledSurvival σ δ h k) u)
        (stoppedError R (sampledSurvival σ δ h k) u) (sampledSurvival σ δ h k) k u := by
    refine stoppedCount_recurrence hf (query_survival_grid σ hd hs k) ?_ ?_ hum
    · simp [sampledSurvival, profile_start]
    · have hk' : (k : ℝ) ≠ 0 := by positivity
      simp [sampledSurvival, div_self hk', Query.profile_one]
  exact stopped_failure_tail hf ha hm (fun σ _ => hrec σ) hk hu

end KiwiLean.P5a
