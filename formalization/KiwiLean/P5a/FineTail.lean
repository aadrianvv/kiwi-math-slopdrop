module

public import KiwiLean.P5a.FineUnion
public import KiwiLean.P5a.FineClamp

/-!
# From the localized fine-bin tail to a mean bound

The range failure, budget failure and successful greedy completion together
have probability less than one half. Off these events dropping the first
observation costs at most one unit of subsequence length.
-/

@[expose] public section
namespace KiwiLean.P5a

open MeasureTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

private theorem fine_exp_le {H M : ℕ} (hH : 0 < H) (hM : 0 < M) :
    exp (-(128 * ((H * M : ℕ) : ℝ)) / 4) ≤ 1 / 16 := by
  have hm : (1 : ℝ) ≤ ((H * M : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hH hM
  rw [neg_div, exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_trans (by linarith : (16 : ℝ) ≤ 128 * ((H * M : ℕ) : ℝ) / 4 + 1)
      (add_one_le_exp _))

theorem IID.mean_le_of_event (h : IID X μ) {A : Set Ω} {n : ℕ}
    (hn : 0 < n) (ha : μ.real A < 1 / 2) {M : ℝ}
    (hgood : ∀ ω ∉ A, (lis n (sample X ω) : ℝ) ≤ M) :
    meanLis X μ n ≤ 8 * M := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let C := {ω | meanLis X μ n > 8 * (lis n (sample X ω) : ℝ)}
  have hc : μ.real C ≤ 1/2 := by simpa [C] using h.mean_lower_tail (j := 1) le_rfl hn
  by_contra! hbad
  have hsub : Set.univ ⊆ A ∪ C := by
    intro ω _
    by_cases hw : ω ∈ A
    · exact Or.inl hw
    exact Or.inr (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (hgood ω hw) (by norm_num : (0:ℝ) ≤ 8)) hbad)
  have hh := (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  rw [probReal_univ] at hh
  linarith

theorem ClockLaw.fine_mean_bound_max (h : ClockLaw X μ) {a : ℤ → ℝ}
    (he : FineBins.Envelope (X 0) μ a) (ha : ∀ j, 0 ≤ a j) (hs : Summable a)
    {z : ℤ} {H M n : ℕ} (hH : 0 < H) (hM : 0 < M) (hn : 0 < n)
    {A B : Set Ω} (hA : μ.real A ≤ 1/8) (hB : μ.real B ≤ 1/8)
    (hr : ∀ ω ∉ A, ∀ t ≤ n, (z : ℝ) + 1 ≤ walk (sample X ω) t ∧
      walk (sample X ω) t ≤ (z : ℝ) + H - 1)
    (hu : ∀ ω ∉ A, ω ∉ B →
      2 * (∑' j, a j) * maxOccupation (clock μ (X 0)) (walk (sample X ω)) n H / M ≤
        128 * ((H * M : ℕ) : ℝ) / (2 * (exp 1 - 1))) :
    meanLis X μ n ≤ 8 * (1 + 128 * (H : ℝ) * M) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let E := {ω | 128 * H * M ≤ lis n (shift 1 (sample X ω)) ∧
    (∀ t < n, (z : ℝ) ≤ walk (sample X ω) (t+1) ∧
      walk (sample X ω) (t+1) < (z : ℝ) + H) ∧
    FineBins.SmallBudget (clock μ (X 0)) a n H M (sample X ω)}
  have hE : μ.real E ≤ 1/16 :=
    (FineBins.lis_union_clock he h ha hs z hH hM n).trans (fine_exp_le hH hM)
  have hABE : μ.real (A ∪ (B ∪ E)) < 1/2 := by
    refine lt_of_le_of_lt (measureReal_union_le _ _) ?_
    linarith only [hA, hB, hE, measureReal_union_le (μ := μ) B E]
  refine h.toIID.mean_le_of_event hn hABE ?_
  intro ω hw
  have hω : ω ∉ A := fun hmem => hw (Or.inl hmem)
  have hsmall : lis n (shift 1 (sample X ω)) ≤ 128 * H * M := by
    by_contra! hlt
    refine hw (Or.inr (Or.inr ⟨hlt.le, ?_, hu ω hω (fun hb => hw (Or.inr (Or.inl hb)))⟩))
    intro t ht
    obtain ⟨hl, hu'⟩ := hr ω hω (t+1) ht
    constructor <;> linarith only [hl, hu']
  have hnat : lis n (sample X ω) ≤ 1 + 128 * H * M := by
    refine (lis_mono (sample X ω) (show n ≤ 1 + n by omega)).trans ?_
    exact (lis_add_le 1 n _).trans (Nat.add_le_add (lis_le_n _ _) hsmall)
  exact_mod_cast hnat

/-- Reduction of the continuous mean bound to a single padded spatial root. -/
theorem ClockLaw.fine_mean_bound (h : ClockLaw X μ) {a : ℤ → ℝ}
    (he : FineBins.Envelope (X 0) μ a) (ha : ∀ j, 0 ≤ a j) (hs : Summable a)
    {z : ℤ} {H M n : ℕ} (hH : 0 < H) (hM : 0 < M) (hn : 0 < n)
    {A B : Set Ω} (hA : μ.real A ≤ 1/8) (hB : μ.real B ≤ 1/8)
    (hr : ∀ ω ∉ A, ∀ t ≤ n, (z : ℝ) + 1 ≤ walk (sample X ω) t ∧
      walk (sample X ω) t ≤ (z : ℝ) + H - 1)
    (hu : ∀ ω ∉ B,
      2 * (∑' j, a j) * occupation (clock μ (X 0)) (walk (sample X ω)) n z H / M ≤
        128 * ((H * M : ℕ) : ℝ) / (2 * (exp 1 - 1))) :
    meanLis X μ n ≤ 8 * (1 + 128 * (H : ℝ) * M) := by
  refine h.fine_mean_bound_max he ha hs hH hM hn hA hB hr ?_
  intro ω hω hw
  have hm := h.maxOccupation_le_root (r := z) (n := n) hH (walk (sample X ω))
    (fun t ht => hr ω hω t ht.le)
  refine le_trans ?_ (hu ω hw)
  have hs' : 0 ≤ ∑' j, a j := tsum_nonneg ha
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)

end KiwiLean.P5a
