module

public import KiwiLean.P5a.DenseDecode

/-!
# Correctness of predictable replay

A matching record list may be chosen using the whole path.  For each
boundary the predictable replay agrees with the sampled cuts on that path.
-/

@[expose] public section
namespace KiwiLean.P5a.DenseDecode
open Finset ClockCut

theorem advance_eq {Q : ℕ → ℝ} {s : ℝ} (h : ClockCut.Valid Q s) {p u v : ℕ}
    (hp : p ≤ u) (hu : u ≤ v) (t : ℕ) :
    advance Q s t (min p (t+1)) (skipped Q s p u + kept Q s u v) =
      min (last Q s p v) (t + 1) := by
  have hpl := (h.pointer_bounds (hp.trans hu)).1
  have he : skipped Q s 0 p + (skipped Q s p u + kept Q s u v) = level Q s v + 1 := by
    rw [← add_assoc, skipped_add Q s (Nat.zero_le _) hp, skipped_kept Q s hu, h.count_through]
  rw [advance, sum_boole, Nat.cast_id]
  conv_rhs => rw [← card_range (min _ _)]
  congr 1
  ext r
  rw [mem_filter, mem_range, mem_range]
  by_cases hpt : p ≤ t
  · rw [min_eq_left (show p ≤ t+1 by omega), base,
      min_eq_left (show p ≤ t+1 by omega), he, Nat.add_lt_add_iff_right,
      ← h.level_last (hp.trans hu)]
    constructor
    · rintro ⟨hr, h₁ | h₂⟩
      · exact lt_min (h₁.trans_le hpl) hr
      · exact lt_min (lt_of_not_ge fun hn => h₂.not_ge (h.level_mono hn)) hr
    · intro hr
      obtain ⟨hr₁, hr₂⟩ := lt_min_iff.mp hr
      refine ⟨hr₂, ?_⟩
      by_cases hm : (marks Q s p v).Nonempty
      · exact .inr (h.level_before_mark (mem_marks.mp (last_mem hm)).2 hr₁)
      · exact .inl (by simpa [last, hm] using hr₁)
  · omega

/-- The witnesses for an exact skip/keep encoding. The underlying time
intervals and untruncated pointers are used only in the correctness proof. -/
structure Matches (P : ℕ → ℕ → ℝ) (s : ℕ → ℝ) (l : List (ℕ × ℕ))
    (a b p : ℕ → ℕ) (M : ℕ) : Prop where
  clock : ∀ i < M, ClockCut.Valid (P i) (s i)
  bounds : ∀ i < M, p i ≤ a i ∧ a i ≤ b i
  zero : p 0 = 0
  step : ∀ i < M, p (i+1) = last (P i) (s i) (p i) (b i)
  data : ∀ i < M, entry l i =
    (skipped (P i) (s i) (p i) (a i), kept (P i) (s i) (a i) (b i))

namespace Matches
variable {P : ℕ → ℕ → ℝ} {s : ℕ → ℝ} {l : List (ℕ × ℕ)}
    {a b p : ℕ → ℕ} {M i : ℕ}
    (h : Matches P s l a b p M)
include h

theorem pointer_eq (hi : i ≤ M) (t : ℕ) :
    pointer P s l t i = min (p i) (t+1) := by
  induction i with
  | zero => simp [pointer, h.zero]
  | succ i ih =>
    rw [pointer, ih (Nat.le_of_succ_le hi), h.data i hi, h.step i hi]
    exact advance_eq (h.clock i hi) (h.bounds i hi).1 (h.bounds i hi).2 _

theorem active_iff (hi : i < M) (t : ℕ) :
    active P s l i t ↔ t ∈ cut (P i) (s i) (a i) (b i) := by
  obtain ⟨hp, hab⟩ := h.bounds i hi
  by_cases hpt : p i ≤ t
  · simp only [active, start, base, h.pointer_eq hi.le, h.data i hi,
      min_eq_left (show p i ≤ t+1 by omega), hpt, true_and]
    exact (h.clock i hi).active_counts hp _ _
  · constructor
    · intro ht
      have h₁ := ht.1
      rw [h.pointer_eq hi.le] at h₁
      omega
    · intro ht
      exact False.elim (hpt (hp.trans (mem_Ico.mp (cut_subset _ _ _ _ ht)).1))

theorem target_eq (hi : i < M) {t : ℕ} (ht : t ∈ cut (P i) (s i) (a i) (b i)) :
    target P s l i t = fraction (P i) (s i) (a i) (b i) t := by
  have hp := (h.bounds i hi).1
  have hpt := hp.trans (mem_Ico.mp (cut_subset _ _ _ _ ht)).1
  simp only [target, start, base, h.pointer_eq hi.le, h.data i hi,
    min_eq_left (show p i ≤ t+1 by omega)]
  exact (h.clock i hi).target_counts hp ht

end Matches

end KiwiLean.P5a.DenseDecode

namespace KiwiLean.P5a.DenseScan.Valid
open ClockCut

variable {P : ℕ → ℕ → ℝ} {s : ℝ} {a b : ℕ → ℕ} {M n i : ℕ}
    (v : Valid P s a b M n)
include v

theorem matches_records :
    DenseDecode.Matches P (fun _ => s) (records P s a b M) a b (pointer P s b) M where
  clock := v.clock
  bounds i hi := ⟨v.pointer_le_start hi, (v.bounds i hi).1⟩
  zero := rfl
  step _ _ := rfl
  data i hi := by rw [DenseDecode.entry, records_get hi]; rfl

theorem decode_active (hi : i < M) (t : ℕ) :
    DenseDecode.active P (fun _ => s) (records P s a b M) i t ↔
      t ∈ cut (P i) s (a i) (b i) :=
  v.matches_records.active_iff hi t

theorem decode_target (hi : i < M) {t : ℕ} (ht : t ∈ cut (P i) s (a i) (b i)) :
    DenseDecode.target P (fun _ => s) (records P s a b M) i t =
      fraction (P i) s (a i) (b i) t :=
  v.matches_records.target_eq hi ht

end KiwiLean.P5a.DenseScan.Valid
