module

public import KiwiLean.P5a.DenseScan

/-!
# Recovering the sampled cuts from the dense records

Only the clock trajectory and the record list enter the decoder.
A record of total size zero leaves the pointer unchanged.
-/

@[expose] public section
namespace KiwiLean.P5a.DenseScan

open Finset ClockCut

/-- Find the last mark in a scan of length `q`, measured in marks.
A missing requested mark (possible for arbitrary input) leaves the pointer fixed. -/
noncomputable def advance (Q : ℕ → ℝ) (s : ℝ) (p q : ℕ) : ℕ := by
  classical
  exact if h : ∃ t, 0 < q ∧ mark Q s t ∧ level Q s t + 1 = skipped Q s 0 p + q then
    h.choose else p

theorem advance_eq_last {Q : ℕ → ℝ} {s : ℝ} (h : ClockCut.Valid Q s)
    {p u v : ℕ} (hp : p ≤ u) (hu : u ≤ v) :
    advance Q s p (skipped Q s p u + kept Q s u v) = last Q s p v := by
  have he : skipped Q s 0 p + (skipped Q s p u + kept Q s u v) = level Q s v + 1 := by
    rw [← add_assoc, skipped_add Q s (Nat.zero_le _) hp, skipped_kept Q s hu, h.count_through]
  have hq : skipped Q s p u + kept Q s u v = (marks Q s p v).card := by
    apply Nat.add_left_cancel (n := skipped Q s 0 p)
    rw [he, ← h.count_through]
    exact (skipped_kept Q s (hp.trans hu)).symm
  rw [advance]
  split
  next he' =>
    obtain ⟨hq', hm, ht⟩ := he'.choose_spec
    have hM := card_pos.mp (hq ▸ hq' : 0 < (marks Q s p v).card)
    apply h.mark_unique hm (mem_marks.mp (last_mem hM)).2
    rw [h.level_last (hp.trans hu)]
    exact Nat.add_right_cancel (ht.trans he)
  next hn =>
    by_cases hM : (marks Q s p v).Nonempty
    · exact False.elim (hn ⟨last Q s p v, hq.symm ▸ card_pos.mpr hM,
        (mem_marks.mp (last_mem hM)).2, by rw [h.level_last (hp.trans hu), he]⟩)
    · simp [last, hM]

/-- Replay each record, including marks at the current pointer. -/
noncomputable def replay (P : ℕ → ℕ → ℝ) (s : ℝ) (l : List (ℕ × ℕ)) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let z := l[i]?.getD (0, 0)
    advance (P i) s (replay P s l i) (z.1 + z.2)

/-- Two absolute mark indices identifying the cut. -/
noncomputable def indices (P : ℕ → ℕ → ℝ) (s : ℝ) (l : List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ :=
  let z := l[i]?.getD (0, 0)
  let u := skipped (P i) s 0 (replay P s l i) + z.1
  (u, u + z.2 - 1)

namespace Valid

variable {P : ℕ → ℕ → ℝ} {s : ℝ} {a b : ℕ → ℕ} {M n i : ℕ}
    (v : Valid P s a b M n)
include v

theorem replay_records (hi : i ≤ M) :
    replay P s (records P s a b M) i = pointer P s b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [replay, records_get hi, pointer, ih (Nat.le_of_succ_le hi)]
    exact advance_eq_last (v.clock i hi) (v.pointer_le_start hi) (v.bounds i hi).1

theorem active_records (hi : i < M) (t : ℕ) :
    let u := indices P s (records P s a b M) i
    active (P i) s u.1 u.2 t ↔ t ∈ cut (P i) s (a i) (b i) := by
  simp only [indices, records_get hi, v.replay_records hi.le]
  exact (v.clock i hi).active_counts (v.pointer_le_start hi) _ _

theorem target_records (hi : i < M) {t : ℕ} (ht : t ∈ cut (P i) s (a i) (b i)) :
    let u := indices P s (records P s a b M) i
    target (P i) s u.1 u.2 t = fraction (P i) s (a i) (b i) t := by
  simp only [indices, records_get hi, v.replay_records hi.le]
  exact (v.clock i hi).target_counts (v.pointer_le_start hi) ht

end Valid
end KiwiLean.P5a.DenseScan
