module

public import KiwiLean.P5a.FineWords
public import KiwiLean.P5a.FineHits
public import KiwiLean.P5a.FineBudget
public import KiwiLean.P5a.FineTargets
public import KiwiLean.P5a.FineConditional

/-!
# Union bound over greedy fine-bin schedules

On paths confined to one fixed spatial root, a long increasing subsequence
produces a word completed by the greedy algorithm. For each word its target
before the next observation is predictable. Intersecting with the small
occupation event bounds the compensator, so the hit tail can be summed
over the finite family of words.
-/

@[expose] public section
namespace KiwiLean.P5a.FineBins

open Filter MeasureTheory ProbabilityTheory Real Finset
open scoped ProbabilityTheory

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
  {a : ℤ → ℝ} {K : ℝ → ℝ} {C : ℝ} {n H M : ℕ} {l : List ℕ}

/-- Event that the pathwise bound on the compensator is small. -/
def SmallBudget (K : ℝ → ℝ) (a : ℤ → ℝ) (n H M : ℕ) (x : ℕ → ℝ) : Prop :=
  2 * (∑' j, a j) * maxOccupation K (walk x) n H / M ≤
    128 * ((H * M : ℕ) : ℝ) / (2 * (exp 1 - 1))

private noncomputable def labels (X : ℕ → Ω → ℝ) (z : ℤ) (H M : ℕ)
    (ω : Ω) (t : ℕ) : ℕ :=
  bin z H M (walk (sample X ω) (t + 1))

private theorem measurable_labels (h : ClockLaw X μ) (z : ℤ) (H M : ℕ)
    {t r : ℕ} (hr : r < t) :
    Measurable[walkPast h.meas t] (fun ω => labels X z H M ω r) :=
  (measurable_bin z H M).comp ((measurable_position h.meas (r + 1)).mono
    ((walkPast h.meas).mono (Nat.succ_le_of_lt hr)) le_rfl)

/-- One candidate word. No localization is needed here. -/
private theorem word_tail (he : Envelope (X 0) μ a) (h : ClockLaw X μ)
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a)
    (hK : ∀ x, 0 ≤ K x) (hC : ∀ x, K x ≤ C) (hnear : ∀ x, |x| ≤ 2 → 1 ≤ K x)
    (z : ℤ) (hH : 0 < H) (hM : 0 < M) (hl : l ∈ words (H * M)) (n : ℕ) :
    μ.real {ω | count (labels X z H M ω) l n = 128 * (H * M) ∧
      SmallBudget K a n H M (sample X ω)} ≤ exp (-(128 * ((H * M : ℕ) : ℝ)) / 2) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨_, hord, hlt⟩ := mem_words.mp hl
  let Y := labels X z H M
  let Z (t : ℕ) (ω : Ω) : ℝ :=
    if count (Y ω) l t < l.length ∧ target (Y ω) l t = Y ω t then 1 else 0
  let s (ω : Ω) := schedule z M (Y ω) l
  let P (t : ℕ) (ω : Ω) := a ⌊walk (sample X ω) t - (s ω t : ℝ)⌋ / M
  have ht (t : ℕ) : Measurable[walkPast h.meas t] (fun ω => target (Y ω) l t) :=
    @measurable_target t Ω (walkPast h.meas t) Y (fun _ hr => measurable_labels h z H M hr) l
  have had (t : ℕ) : Measurable[walkPast h.meas (t+1)] (Z t) := by
    have hcnt : Measurable[walkPast h.meas t] (fun ω => count (Y ω) l t) :=
      @measurable_count t Ω (walkPast h.meas t) Y (fun _ hr => measurable_labels h z H M hr) l
    have hsub := (walkPast h.meas).mono (Nat.le_succ t)
    exact Measurable.ite ((measurableSet_lt (hcnt.mono hsub le_rfl) measurable_const).inter
      (measurableSet_eq_fun ((ht t).mono hsub le_rfl)
        (measurable_labels h z H M (Nat.lt_succ_self t)))) measurable_const measurable_const
  have hz (t : ℕ) (ω : Ω) : Z t ω = 0 ∨ Z t ω = 1 := by
    unfold Z
    split <;> simp
  have hp (t : ℕ) : μ[Z t | walkPast h.meas t] ≤ᵐ[μ] P t := by
    refine he.conditional h ha hM (z := fun ω => s ω t)
      (y := fun ω => (z : ℝ) + (target (Y ω) l t : ℝ) / M) ?_ ?_ (had t) (hz t) ?_
    · exact (measurable_of_countable (fun b : ℕ => z + ((b / M : ℕ) : ℤ))).comp (ht t)
    · exact (measurable_of_countable (fun b : ℕ => (z : ℝ) + (b : ℝ) / M)).comp (ht t)
    · intro ω hω
      have heq : target (Y ω) l t = Y ω t := by
        simp only [Z, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at hω
        exact hω.2
      exact bin_bounds (z := z) (y := walk (sample X ω) (t+1)) hM
        (target_lt (Y ω) (Nat.mul_pos hH hM) hlt t) heq.symm
  refine le_trans (measureReal_mono ?_ (measure_ne_top μ _)) (hit_tail (μ := μ) (ℱ := walkPast h.meas)
    (n := n) (Z := Z) (P := P) (fun t _ => had t) (fun t _ => hz t)
    (fun t _ => hp t) (128 * ((H * M : ℕ) : ℝ)))
  rintro ω ⟨hcnt, hsmall⟩
  constructor
  · have hEq := count_real_eq_sum (Y ω) l n
    change count (Y ω) l n = _ at hcnt
    rw [hcnt, Nat.cast_mul, Nat.cast_ofNat] at hEq
    exact hEq.le
  · have hsched : IsSchedule z H (s ω) := isSchedule z (Y ω) hH hM hord hlt
    exact (sum_le_maxOccupation (P := fun t => P t ω) (S := walk (sample X ω))
      (n := n) hK hC hnear ha hs (Nat.cast_pos.mpr hM) hsched (fun _ _ => le_rfl)).trans hsmall

/-- The localized tail for a fixed integer root. The budget event is an
intersection, so the kernel bound requires no conditioning on the path. -/
theorem lis_union (he : Envelope (X 0) μ a) (h : ClockLaw X μ)
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a)
    (hK : ∀ x, 0 ≤ K x) (hC : ∀ x, K x ≤ C) (hnear : ∀ x, |x| ≤ 2 → 1 ≤ K x)
    (z : ℤ) (hH : 0 < H) (hM : 0 < M) (n : ℕ) :
    μ.real {ω | 128 * H * M ≤ lis n (shift 1 (sample X ω)) ∧
      (∀ t < n, (z : ℝ) ≤ walk (sample X ω) (t+1) ∧
        walk (sample X ω) (t+1) < (z : ℝ) + H) ∧
      2 * (∑' j, a j) * maxOccupation K (walk (sample X ω)) n H / M ≤
        128 * ((H * M : ℕ) : ℝ) / (2 * (exp 1 - 1))} ≤
      exp (-(128 * ((H * M : ℕ) : ℝ)) / 4) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let E (w : List ℕ) := {ω | count (labels X z H M ω) w n = 128 * (H * M) ∧
    SmallBudget K a n H M (sample X ω)}
  refine le_trans (measureReal_mono ?_ (measure_ne_top μ _)) (words_union (μ := μ) (H * M) E
    fun _ hw => word_tail he h ha hs hK hC hnear z hH hM hw n)
  rintro ω ⟨hk, hrange, hsmall⟩
  rw [Nat.mul_assoc] at hk
  obtain ⟨w, hlen, hord, hlt, hcnt⟩ := exists_lis_word (sample X ω) hM hrange hk
  exact Set.mem_iUnion₂.mpr ⟨w, mem_words.mpr ⟨hlen, hord, hlt⟩, hcnt, hsmall⟩

/-- Specialization to the occupation clock of the increment distribution. -/
theorem lis_union_clock (he : Envelope (X 0) μ a) (h : ClockLaw X μ)
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a) (z : ℤ)
    (hH : 0 < H) (hM : 0 < M) (n : ℕ) :
    μ.real {ω | 128 * H * M ≤ lis n (shift 1 (sample X ω)) ∧
      (∀ t < n, (z : ℝ) ≤ walk (sample X ω) (t+1) ∧
        walk (sample X ω) (t+1) < (z : ℝ) + H) ∧
      2 * (∑' j, a j) * maxOccupation (clock μ (X 0)) (walk (sample X ω)) n H / M ≤
        128 * ((H * M : ℕ) : ℝ) / (2 * (exp 1 - 1))} ≤
      exp (-(128 * ((H * M : ℕ) : ℝ)) / 4) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hi := h.square.integrable (by norm_num)
  exact lis_union he h ha hs (clock_nonneg hi h.centered) (clock_le hi) h.near z hH hM n

end KiwiLean.P5a.FineBins
