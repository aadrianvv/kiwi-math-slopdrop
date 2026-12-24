module

public import KiwiLean.P5a.Clock
public import KiwiLean.P5a.Lis

/-!
# Monotone occupation in a fixed spatial root

A target is a unit cell with integer left endpoint. The clock of a cell
averages its two endpoint clocks. Finite partial schedules extend by
taking the greatest prescribed target so far, starting at the left edge.
-/

@[expose] public section
namespace KiwiLean.P5a
open Finset MeasureTheory
open scoped BigOperators

/-- Singleton clock for the unit cell with left endpoint `a`. -/
noncomputable def cellClock (K : ℝ → ℝ) (a : ℤ) (x : ℝ) : ℝ :=
  (K (x - a) + K (x - (a + 1 : ℤ))) / 2

/-- A nondecreasing schedule inside the width-`H` root starting at `r`. -/
def IsSchedule (r : ℤ) (H : ℕ) (z : ℕ → ℤ) : Prop :=
  Monotone z ∧ ∀ t, z t ∈ Ico r (r + H)

noncomputable def scheduleScore (K : ℝ → ℝ) (S : ℕ → ℝ) (n : ℕ) (z : ℕ → ℤ) : ℝ :=
  ∑ t ∈ range n, cellClock K (z t) (S t)

/-- Optimal monotone occupation score in a fixed root. -/
noncomputable def occupation (K : ℝ → ℝ) (S : ℕ → ℝ) (n : ℕ) (r : ℤ) (H : ℕ) : ℝ :=
  sSup (scheduleScore K S n '' {z | IsSchedule r H z})

variable {K : ℝ → ℝ} {S : ℕ → ℝ} {n H : ℕ} {r : ℤ}

theorem cellClock_nonneg (hK : ∀ x, 0 ≤ K x) (a : ℤ) (x : ℝ) :
    0 ≤ cellClock K a x :=
  div_nonneg (add_nonneg (hK _) (hK _)) (by norm_num)

theorem scheduleScores_finite (K : ℝ → ℝ) (S : ℕ → ℝ) (n : ℕ) (r : ℤ) (H : ℕ) :
    (scheduleScore K S n '' {z | IsSchedule r H z}).Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton (0 : ℝ)).subset ?_
    rintro _ ⟨z, _, rfl⟩
    simp [scheduleScore]
  | succ n ih =>
    have h := ((Ico r (r + H)).finite_toSet.image (fun i => cellClock K i (S n)))
    refine (ih.image2 (· + ·) h).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    exact Set.mem_image2.mpr ⟨_, ⟨z, hz, rfl⟩, _, ⟨z n, hz.2 n, rfl⟩,
      (sum_range_succ _ _).symm⟩

theorem scheduleScore_le_occupation (K : ℝ → ℝ) (S : ℕ → ℝ) (n : ℕ)
    {z : ℕ → ℤ} (hz : IsSchedule r H z) :
    scheduleScore K S n z ≤ occupation K S n r H :=
  le_csSup (scheduleScores_finite K S n r H).bddAbove ⟨z, hz, rfl⟩

theorem occupation_attained (K : ℝ → ℝ) (S : ℕ → ℝ) (n : ℕ) (r : ℤ) (hH : 0 < H) :
    ∃ z, IsSchedule r H z ∧ occupation K S n r H = scheduleScore K S n z := by
  classical
  have hf := scheduleScores_finite K S n r H
  have hz : IsSchedule r H (fun _ => r) :=
    ⟨monotone_const, fun _ => mem_Ico.mpr ⟨le_rfl, by change r < r + H; omega⟩⟩
  obtain ⟨v, hv, hmax⟩ := exists_max_image hf.toFinset id
    ⟨_, hf.mem_toFinset.mpr ⟨_, hz, rfl⟩⟩
  obtain ⟨z, h, rfl⟩ := hf.mem_toFinset.mp hv
  refine ⟨z, h, le_antisymm ?_ (scheduleScore_le_occupation K S n h)⟩
  exact csSup_le ⟨_, ⟨z, h, rfl⟩⟩ fun w hw => hmax w (hf.mem_toFinset.mpr hw)

theorem occupation_nonneg (hK : ∀ x, 0 ≤ K x) (S : ℕ → ℝ) (n : ℕ) (r : ℤ) (hH : 0 < H) :
    0 ≤ occupation K S n r H := by
  obtain ⟨z, _, hz⟩ := occupation_attained K S n r hH
  rw [hz]
  exact sum_nonneg fun _ _ => cellClock_nonneg hK _ _

theorem occupation_le {C : ℝ} (hK : ∀ x, K x ≤ C) (S : ℕ → ℝ) (n : ℕ) (r : ℤ) (hH : 0 < H) :
    occupation K S n r H ≤ n * C := by
  obtain ⟨z, _, hz⟩ := occupation_attained K S n r hH
  rw [hz]
  refine le_trans (b := ∑ _t ∈ range n, C) (sum_le_sum fun t _ => ?_) (by simp)
  unfold cellClock
  linarith only [hK (S t - z t), hK (S t - (z t + 1 : ℤ))]

/-- An ordered finite assignment of cells to sets of times extends to all times.
It suffices that any two prescriptions at the same time agree. -/
theorem exists_schedule_extension {ι : Type*} (u : Finset ι)
    (I : ι → Finset ℕ) (a : ι → ℤ) (hH : 0 < H)
    (ha : ∀ i ∈ u, a i ∈ Ico r (r + H))
    (horder : ∀ i ∈ u, ∀ j ∈ u, ∀ t ∈ I i, ∀ v ∈ I j, t ≤ v → a i ≤ a j) :
    ∃ z, IsSchedule r H z ∧ ∀ i ∈ u, ∀ t ∈ I i, z t = a i := by
  classical
  let seen (t : ℕ) := insert r ((u.filter fun i => ∃ v ∈ I i, v ≤ t).image a)
  have hr (t : ℕ) : r ∈ seen t := mem_insert_self _ _
  let z (t : ℕ) := (seen t).max' ⟨r, hr t⟩
  have hseen (t : ℕ) (b : ℤ) :
      b ∈ seen t ↔ b = r ∨ ∃ i ∈ u, (∃ v ∈ I i, v ≤ t) ∧ a i = b := by
    simp [seen, and_assoc]
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · intro s t hst
    apply max'_le
    intro b hb
    apply le_max'
    rcases (hseen s b).mp hb with rfl | ⟨i, hi, ⟨v, hv, h⟩, rfl⟩
    · exact hr _
    · exact (hseen t _).mpr (.inr ⟨i, hi, ⟨v, hv, h.trans hst⟩, rfl⟩)
  · intro t
    refine mem_Ico.mpr ⟨le_max' _ _ (hr t), ?_⟩
    rcases (hseen t (z t)).mp (max'_mem _ _) with h | ⟨i, hi, _, h⟩
    · omega
    · exact h ▸ (mem_Ico.mp (ha i hi)).2
  · intro i hi t ht
    refine le_antisymm (max'_le _ _ _ ?_) (le_max' _ _
      ((hseen t _).mpr (.inr ⟨i, hi, ⟨t, ht, le_rfl⟩, rfl⟩)))
    intro b hb
    rcases (hseen t b).mp hb with rfl | ⟨j, hj, ⟨v, hv, h⟩, rfl⟩
    · exact (mem_Ico.mp (ha i hi)).1
    · exact horder j hj i hi v hv t ht h

theorem partial_score_le_occupation (hK : ∀ x, 0 ≤ K x) (S : ℕ → ℝ)
    {ι : Type*} (u : Finset ι) (I : ι → Finset ℕ) (a : ι → ℤ)
    (hH : 0 < H) (ha : ∀ i ∈ u, a i ∈ Ico r (r + H))
    (hI : ∀ i ∈ u, I i ⊆ range n) (hd : (↑u : Set ι).PairwiseDisjoint I)
    (horder : ∀ i ∈ u, ∀ j ∈ u, ∀ t ∈ I i, ∀ v ∈ I j, t ≤ v → a i ≤ a j) :
    (∑ i ∈ u, ∑ t ∈ I i, cellClock K (a i) (S t)) ≤ occupation K S n r H := by
  obtain ⟨z, hz, he⟩ := exists_schedule_extension u I a hH ha horder
  have hsub : u.biUnion I ⊆ range n := by
    intro t ht
    obtain ⟨i, hi, hti⟩ := mem_biUnion.mp ht
    exact hI i hi hti
  apply le_trans _ (scheduleScore_le_occupation K S n hz)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => cellClock_nonneg hK _ _)
  rw [sum_biUnion hd]
  refine sum_le_sum fun i hi => sum_le_sum fun t ht => ?_
  rw [he i hi t ht]

/-- A subsequence of positions in the closed interval `[r,r+H]` can be
matched cell by cell, including the right endpoint. -/
theorem card_le_occupation (hK : ∀ x, 0 ≤ K x) (hpos : ∀ x : ℝ, |x| ≤ 2 → 1 ≤ K x)
    (hH : 0 < H) {s : Finset ℕ} (hs : s ⊆ range n) (hm : MonotoneOn S (s : Set ℕ))
    (hS : ∀ t ∈ s, r ≤ S t ∧ S t ≤ r + (H : ℝ)) :
    (s.card : ℝ) ≤ occupation K S n r H := by
  let a (t : ℕ) := min ⌊S t⌋ (r + (H : ℤ) - 1)
  have ha (t : ℕ) (ht : t ∈ s) : a t ∈ Ico r (r + H) := by
    have := Int.le_floor.mpr (hS t ht).1
    unfold a
    rw [mem_Ico]
    omega
  have hm' : MonotoneOn a (s : Set ℕ) := fun _ hi _ hj hij =>
    min_le_min (Int.floor_mono (hm hi hj hij)) le_rfl
  have hd : (s : Set ℕ).PairwiseDisjoint (fun t => ({t} : Finset ℕ)) := by
    intro i _ j _ hij
    simp [hij]
  have h := partial_score_le_occupation hK S s (fun t => {t}) a hH ha
    (fun i hi => singleton_subset_iff.mpr (hs hi)) hd (by
      intro i hi j hj t ht v hv
      rw [mem_singleton.mp ht, mem_singleton.mp hv]
      exact fun hij => hm' hi hj hij)
  simp only [sum_singleton] at h
  refine le_trans (b := ∑ _t ∈ s, (1 : ℝ)) (by simp) (le_trans (sum_le_sum ?_) h)
  intro t ht
  have h₁ : (a t : ℝ) ≤ S t :=
    (Int.cast_le.mpr (min_le_left _ _)).trans (Int.floor_le _)
  have h₂ : S t ≤ (a t : ℝ) + 1 := by
    unfold a
    rcases le_total ⌊S t⌋ (r + (H : ℤ) - 1) with hle | hle
    · rw [min_eq_left hle]
      exact (Int.lt_floor_add_one _).le
    · rw [min_eq_right hle]
      push_cast
      linarith only [(hS t ht).2]
  have h₃ := hpos (S t - a t) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have h₄ := hpos (S t - (a t + 1 : ℤ)) (by
    push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩)
  unfold cellClock
  linarith only [h₃, h₄]

/-- Positive spatial scaling leaves the order unchanged. -/
theorem lis_le_scaled_occupation (hK : ∀ x, 0 ≤ K x)
    (hpos : ∀ x : ℝ, |x| ≤ 2 → 1 ≤ K x) (hH : 0 < H)
    {c : ℝ} (hc : 0 < c) {x : ℕ → ℝ}
    (hS : ∀ t < n, r ≤ c * walk x t ∧ c * walk x t ≤ r + (H : ℝ)) :
    (lis n x : ℝ) ≤ occupation K (fun t => c * walk x t) n r H := by
  rw [← Nat.le_floor_iff (occupation_nonneg hK _ _ _ hH)]
  apply lis_le
  intro s hs hm
  apply Nat.le_floor
  apply card_le_occupation hK hpos hH hs
  · exact fun _ hi _ hj hij => mul_le_mul_of_nonneg_left (hm hi hj hij) hc.le
  · exact fun t ht => hS t (mem_range.mp (hs ht))

theorem lis_le_occupation (hK : ∀ x, 0 ≤ K x)
    (hpos : ∀ x : ℝ, |x| ≤ 2 → 1 ≤ K x) (hH : 0 < H) {x : ℕ → ℝ}
    (hS : ∀ t < n, r ≤ walk x t ∧ walk x t ≤ r + (H : ℝ)) :
    (lis n x : ℝ) ≤ occupation K (walk x) n r H := by
  simpa using lis_le_scaled_occupation hK hpos hH (c := 1) zero_lt_one
    (x := x) (n := n) (r := r) (by simpa using hS)

/-- Every centered, nondegenerate square-integrable increment law admits a
single choice of spatial units for all rooted occupation comparisons. -/
theorem exists_lis_clock_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (hμ : ∫ ω, X ω ∂μ = 0)
    (hpos : 0 < ∫ ω, X ω ^ 2 ∂μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : ℕ → ℝ) (n : ℕ) (r : ℤ) (H : ℕ), 0 < H →
      (∀ t < n, r ≤ c * walk x t ∧ c * walk x t ≤ r + (H : ℝ)) →
      (lis n x : ℝ) ≤ occupation (clock μ (fun ω => c * X ω))
        (fun t => c * walk x t) n r H := by
  obtain ⟨c, hc, hcX, hcμ, _, hK⟩ := exists_clock_scale hX hμ hpos
  exact ⟨c, hc, fun _ _ _ _ hH =>
    lis_le_scaled_occupation (clock_nonneg (hcX.integrable (by norm_num)) hcμ) hK hH hc⟩

/-- Mean over unit cells. On `Ico a b` this gives half weights to the outer
endpoints `a,b` and full weights to the interior endpoints, divided by `b-a`. -/
noncomputable def blockClock (K : ℝ → ℝ) (B : Finset ℤ) (x : ℝ) : ℝ :=
  𝔼 a ∈ B, cellClock K a x

theorem blockClock_nonneg (hK : ∀ x, 0 ≤ K x) (B : Finset ℤ) (x : ℝ) :
    0 ≤ blockClock K B x := expect_nonneg fun a _ => cellClock_nonneg hK a x

theorem blockClock_trapezoid (K : ℝ → ℝ) (x : ℝ) (a b : ℤ) :
    blockClock K (Ico a b) x =
      ((∑ i ∈ Ico a b, K (x - i)) + (∑ i ∈ Ico (a + 1) (b + 1), K (x - i))) /
        2 / (Ico a b).card := by
  unfold blockClock cellClock
  rw [expect_eq_sum_div_card, ← sum_div, sum_add_distrib,
    sum_Ico_add' (fun i : ℤ => K (x - i)) a b 1]

theorem card_mul_blockClock_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (hμ : ∫ ω, X ω ∂μ = 0)
    (x : ℝ) (B : Finset ℤ) :
    B.card * blockClock (clock μ X) B x ≤
      4 * (∫ ω, X ω ^ 2 ∂μ) + 2 * ∫ ω, |X ω| ∂μ := by
  have h := sum_clock_le hX hμ x (B.image (fun i => i + 1))
  rw [sum_image (by intro i _ j _ he; exact add_right_cancel he)] at h
  have hsum := sum_clock_le hX hμ x B
  rcases B.eq_empty_or_nonempty with hB | hB
  · subst B
    simpa using hsum
  have hc : (B.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hB).ne'
  unfold blockClock cellClock
  rw [expect_eq_sum_div_card, mul_div_cancel₀ _ hc, ← sum_div, sum_add_distrib]
  linarith only [h, hsum]

/-- Choose one representative cell per *distinct* block, maximizing its
total score over every visit. This step permits arbitrary repetitions. -/
theorem exists_block_representatives {ι : Type*} (u : Finset ι)
    (B : ι → Finset ℤ) (hB : ∀ i ∈ u, (B i).Nonempty) (f : ι → ℤ → ℝ) :
    ∃ a : Finset ℤ → ℤ, (∀ i ∈ u, a (B i) ∈ B i) ∧
      (∑ i ∈ u, 𝔼 j ∈ B i, f i j) ≤ ∑ i ∈ u, f i (a (B i)) := by
  classical
  let F (b : Finset ℤ) (j : ℤ) := ∑ i ∈ u with B i = b, f i j
  have hchoose (b : Finset ℤ) : ∃ a : ℤ, b.Nonempty →
      a ∈ b ∧ ∀ j ∈ b, F b j ≤ F b a := by
    by_cases hb : b.Nonempty
    · obtain ⟨a, ha, h⟩ := exists_max_image b (F b) hb
      exact ⟨a, fun _ => ⟨ha, h⟩⟩
    · exact ⟨0, fun h => (hb h).elim⟩
  choose a ha using hchoose
  refine ⟨a, fun i hi => (ha _ (hB i hi)).1, ?_⟩
  have hmap : ∀ i ∈ u, B i ∈ u.image B := fun _ hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to hmap, ← sum_fiberwise_of_maps_to hmap
    (fun i => f i (a (B i)))]
  apply sum_le_sum
  intro b hb
  have hne : b.Nonempty := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    exact hB i hi
  calc
    _ = 𝔼 j ∈ b, F b j := by
      unfold F
      rw [expect_sum_comm]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ ≤ F b (a b) := expect_le hne (ha b hne).2
    _ = _ := sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

/-- Ordered block occupation bound. The time sets can be arbitrary disjoint
subsets of the horizon, including empty ones. Ordered spatial blocks may be
repeated without restriction. -/
theorem ordered_blockClock_le_occupation (hK : ∀ x, 0 ≤ K x) (S : ℕ → ℝ)
    {ι : Type*} (u : Finset ι) (I : ι → Finset ℕ) (B : ι → Finset ℤ)
    (hH : 0 < H) (hne : ∀ i ∈ u, (B i).Nonempty)
    (hB : ∀ i ∈ u, B i ⊆ Ico r (r + H))
    (hI : ∀ i ∈ u, I i ⊆ range n) (hd : (↑u : Set ι).PairwiseDisjoint I)
    (horder : ∀ i ∈ u, ∀ j ∈ u, ∀ t ∈ I i, ∀ v ∈ I j, t ≤ v →
      B i = B j ∨ ∀ a ∈ B i, ∀ b ∈ B j, a ≤ b) :
    (∑ i ∈ u, ∑ t ∈ I i, blockClock K (B i) (S t)) ≤ occupation K S n r H := by
  obtain ⟨a, ha, hscore⟩ := exists_block_representatives u B hne
    (fun i j => ∑ t ∈ I i, cellClock K j (S t))
  simp_rw [expect_sum_comm] at hscore
  apply hscore.trans
  apply partial_score_le_occupation hK S u I (fun i => a (B i)) hH
    (fun i hi => hB i hi (ha i hi)) hI hd
  intro i hi j hj t ht v hv htv
  rcases horder i hi j hj t ht v hv htv with he | h
  · rw [he]
  · exact h _ (ha i hi) _ (ha j hj)

end KiwiLean.P5a
