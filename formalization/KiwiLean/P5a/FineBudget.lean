module

public import KiwiLean.P5a.OccupationGlobal

/-!
# Pathwise probability budget for fine bins

A common integer shift of a coarse target schedule is admissible in a
translated root. Grouping the active times by the observed shift gives
a finite sum, which can be enlarged to the full sum of the envelope.
-/

@[expose] public section
namespace KiwiLean.P5a.FineBins

open Finset

variable {K : ℝ → ℝ} {S P : ℕ → ℝ} {n H : ℕ} {r : ℤ} {z : ℕ → ℤ}
  {C M : ℝ} {a : ℤ → ℝ} {u : Finset ℕ}

theorem schedule_shift (hz : IsSchedule r H z) (j : ℤ) :
    IsSchedule (r + j) H (fun t => z t + j) := by
  refine ⟨fun s t hst => add_le_add_left (hz.1 hst) j, fun t => ?_⟩
  obtain ⟨hl, hu⟩ := mem_Ico.mp (hz.2 t)
  change z t + j ∈ Ico (r + j) (r + j + H)
  exact mem_Ico.mpr ⟨by omega, by omega⟩

private theorem width_pos (hz : IsSchedule r H z) : 0 < H := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp (hz.2 0)
  omega

/-- Both endpoints of the shifted cell lie within one unit of the path. -/
theorem one_le_shifted_cellClock (hnear : ∀ x, |x| ≤ 2 → 1 ≤ K x)
    {x : ℝ} {b j : ℤ} (hj : ⌊x - (b : ℝ)⌋ = j) :
    1 ≤ cellClock K (b + j) x := by
  subst j
  have hl := Int.floor_le (x - (b : ℝ))
  have hu := Int.lt_floor_add_one (x - (b : ℝ))
  unfold cellClock
  suffices h : ∀ y : ℝ, x - 1 ≤ y → y ≤ x + 1 → 1 ≤ K (x - y) by
    push_cast
    apply le_div_iff₀ (by norm_num : (0 : ℝ) < 2) |>.mpr
    rw [one_mul, show (2 : ℝ) = 1 + 1 by norm_num]
    exact add_le_add (h _ (by linarith) (by linarith)) (h _ (by linarith) (by linarith))
  intro y hy hy'
  exact hnear _ (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Restrict to an arbitrary set of active times, for instance the times
before the schedule has completed its prescribed hit counts. -/
theorem card_le_maxOccupation (hK : ∀ x, 0 ≤ K x) (hC : ∀ x, K x ≤ C)
    (hnear : ∀ x, |x| ≤ 2 → 1 ≤ K x) (hz : IsSchedule r H z)
    (hu : u ⊆ range n) (j : ℤ) (hj : ∀ t ∈ u, ⌊S t - (z t : ℝ)⌋ = j) :
    (u.card : ℝ) ≤ maxOccupation K S n H := by
  calc
    _ = ∑ _t ∈ u, (1 : ℝ) := by simp
    _ ≤ ∑ t ∈ u, cellClock K (z t + j) (S t) :=
      sum_le_sum fun t ht => one_le_shifted_cellClock hnear (hj t ht)
    _ ≤ scheduleScore K S n (fun t => z t + j) :=
      sum_le_sum_of_subset_of_nonneg hu fun _ _ _ => cellClock_nonneg hK _ _
    _ ≤ occupation K S n (r + j) H := scheduleScore_le_occupation K S n (schedule_shift hz j)
    _ ≤ _ := occupation_le_maxOccupation hC (width_pos hz) S n (r + j)

/-- The finite collection of realized shifts is sufficient, even when
the envelope has infinite support. -/
theorem sum_weights_le_maxOccupation (hK : ∀ x, 0 ≤ K x) (hC : ∀ x, K x ≤ C)
    (hnear : ∀ x, |x| ≤ 2 → 1 ≤ K x) (ha : ∀ j, 0 ≤ a j) (hs : Summable a)
    (hz : IsSchedule r H z) (hu : u ⊆ range n) :
    (∑ t ∈ u, a ⌊S t - (z t : ℝ)⌋) ≤ (∑' j, a j) * maxOccupation K S n H := by
  let shift (t : ℕ) := ⌊S t - (z t : ℝ)⌋
  have hmaps : ∀ t ∈ u, shift t ∈ u.image shift := fun _ ht => mem_image_of_mem _ ht
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ j ∈ u.image shift, a j * maxOccupation K S n H := by
      refine sum_le_sum fun j _ => ?_
      have hj : ∀ t ∈ u.filter (fun t => shift t = j), shift t = j :=
        fun _ ht => (mem_filter.mp ht).2
      have hcard := card_le_maxOccupation hK hC hnear hz ((filter_subset _ u).trans hu) j hj
      calc
        _ = ∑ _t ∈ u with shift _t = j, a j :=
          sum_congr rfl fun t ht => congrArg a (hj t ht)
        _ = a j * ((u.filter fun t => shift t = j).card : ℝ) := by simp [mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left hcard (ha j)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun j _ => ha j))
        (maxOccupation_nonneg hK (width_pos hz) S n)

/-- Pathwise budget, with the stronger unit constant available because both
cell endpoints enjoy the lower bound. -/
theorem sum_subset_le_maxOccupation (hK : ∀ x, 0 ≤ K x) (hC : ∀ x, K x ≤ C)
    (hnear : ∀ x, |x| ≤ 2 → 1 ≤ K x) (ha : ∀ j, 0 ≤ a j) (hs : Summable a)
    (hM : 0 < M) (hz : IsSchedule r H z) (hu : u ⊆ range n)
    (hP : ∀ t ∈ u, P t ≤ a ⌊S t - (z t : ℝ)⌋ / M) :
    (∑ t ∈ u, P t) ≤ (∑' j, a j) * maxOccupation K S n H / M := by
  refine (sum_le_sum hP).trans ?_
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (sum_weights_le_maxOccupation hK hC hnear ha hs hz hu) hM.le

/-- Uniform probability budget for a predictable fine-bin schedule evaluated
on one path. This uses only the schedule of integer parts. -/
theorem sum_le_maxOccupation (hK : ∀ x, 0 ≤ K x) (hC : ∀ x, K x ≤ C)
    (hnear : ∀ x, |x| ≤ 2 → 1 ≤ K x) (ha : ∀ j, 0 ≤ a j) (hs : Summable a)
    (hM : 0 < M) (hz : IsSchedule r H z)
    (hP : ∀ t < n, P t ≤ a ⌊S t - (z t : ℝ)⌋ / M) :
    (∑ t ∈ range n, P t) ≤ 2 * (∑' j, a j) * maxOccupation K S n H / M := by
  refine (sum_subset_le_maxOccupation hK hC hnear ha hs hM hz (Subset.refl (range n))
    (fun t ht => hP t (mem_range.mp ht))).trans ?_
  apply div_le_div_of_nonneg_right _ hM.le
  apply mul_le_mul_of_nonneg_right _ (maxOccupation_nonneg hK (width_pos hz) S n)
  linarith [show 0 ≤ ∑' j, a j from tsum_nonneg ha]

end KiwiLean.P5a.FineBins
