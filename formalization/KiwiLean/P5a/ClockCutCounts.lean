module

public import KiwiLean.P5a.ClockCutPredictable

/-! # Coding canonical cuts by counts

Starting at a pointer p, skip u marks and retain v marks, counting a mark
at the pointer itself. The two counts suffice to recover the active set
and the target fraction, including shared endpoints and empty cuts. -/

@[expose] public section
namespace KiwiLean.P5a.ClockCut
open Finset
open scoped Classical

/-- Number of marks in the half-open interval [p,i). -/
noncomputable def skipped (P : ℕ → ℝ) (s : ℝ) (p i : ℕ) : ℕ :=
  ((Ico p i).filter (mark P s)).card

/-- Number of marks in the closed interval [i,j]. -/
noncomputable def kept (P : ℕ → ℝ) (s : ℝ) (i j : ℕ) : ℕ :=
  (marks P s i j).card

variable {P : ℕ → ℝ} {s : ℝ} {p i j t : ℕ}

theorem skipped_add (P : ℕ → ℝ) (s : ℝ) (hp : p ≤ i) (hi : i ≤ j) :
    skipped P s p i + skipped P s i j = skipped P s p j := by
  have hd : Disjoint (Ico p i) (Ico i j) := disjoint_left.mpr fun k hk₁ hk₂ =>
    (mem_Ico.mp hk₁).2.not_ge (mem_Ico.mp hk₂).1
  rw [skipped, skipped, skipped, ← card_union_of_disjoint (disjoint_filter_filter hd),
    ← filter_union, Ico_union_Ico_eq_Ico hp hi]

theorem skipped_succ (P : ℕ → ℝ) (s : ℝ) (i : ℕ) :
    skipped P s 0 (i + 1) = skipped P s 0 i + if mark P s i then 1 else 0 := by
  simp only [skipped, Nat.Ico_zero_eq_range, range_add_one, filter_insert]
  split <;> simp

theorem skipped_kept (P : ℕ → ℝ) (s : ℝ) (hi : i ≤ j) :
    skipped P s 0 i + kept P s i j = skipped P s 0 (j+1) := by
  have he : kept P s i j = skipped P s i (j+1) := by
    rw [kept, marks, skipped, Ico_add_one_right_eq_Icc]
  rw [he, skipped_add P s (Nat.zero_le i) (by omega)]

theorem skipped_first (h : (marks P s i j).Nonempty) :
    skipped P s 0 (first P s i j) = skipped P s 0 i := by
  obtain ⟨hi, hj⟩ := (mem_marks.mp (first_mem h)).1
  rw [← skipped_add P s (Nat.zero_le i) hi]
  have he : (Ico i (first P s i j)).filter (mark P s) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨hr₁, hr₂⟩ := mem_filter.mp hr
    obtain ⟨hl,hu⟩ := mem_Ico.mp hr₁
    exact hu.not_ge (first_le (mem_marks.mpr ⟨⟨hl, hu.le.trans hj⟩, hr₂⟩))
  simp only [skipped, he, card_empty, add_zero]

namespace Valid
variable (h : Valid P s)
include h

/-- No skipped thresholds means the number of marks through t is one
plus the level at t, the additional mark being boundary zero. -/
theorem count_through (t : ℕ) : skipped P s 0 (t + 1) = level P s t + 1 := by
  induction t with
  | zero => rw [skipped_succ]; simp [level, skipped]
  | succ t ih =>
    rw [skipped_succ, ih]
    have h₁ : level P s t ≤ level P s (t + 1) := h.level_mono (Nat.le_succ t)
    have h₂ := h.level_step t
    split
    · rename_i hm
      rw [mark_succ] at hm
      omega
    · rename_i hm
      rw [mark_succ] at hm
      omega

theorem count_at_mark (ht : mark P s t) : skipped P s 0 t = level P s t := by
  have he := h.count_through t
  rw [skipped_succ, ite_eq_left ht] at he
  exact Nat.add_right_cancel he

theorem endpoint_indices (hp : p ≤ i) (hM : (marks P s i j).Nonempty) :
    let u := skipped P s 0 p + skipped P s p i
    level P s (first P s i j) = u ∧
      level P s (last P s i j) = u + kept P s i j - 1 := by
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := mem_marks.mp (first_mem hM)
  have hij := h₁.trans h₂
  dsimp only
  rw [skipped_add P s (Nat.zero_le _) hp, ← h.count_at_mark h₃, skipped_first hM,
    skipped_kept P s hij, h.count_through, h.level_last hij]
  simp

/-- The retained interval is decoded exactly, including the case v = 0. -/
theorem active_counts (hp : p ≤ i) (j t : ℕ) :
    let u := skipped P s 0 p + skipped P s p i
    active P s u (u + kept P s i j - 1) t ↔ t ∈ cut P s i j := by
  intro u
  by_cases hM : (marks P s i j).Nonempty
  · obtain ⟨h₁, h₂⟩ := h.endpoint_indices hp hM
    simpa only [h₁, h₂, u] using h.active_iff i j t
  · have he := not_nonempty_iff_eq_empty.mp hM
    rw [cut, first, last, dite_eq_right hM, dite_eq_right hM]
    simp only [active, kept, he, card_empty, mem_Ico]
    omega

theorem target_counts (hp : p ≤ i) (ht : t ∈ cut P s i j) :
    let u := skipped P s 0 p + skipped P s p i
    target P s u (u + kept P s i j - 1) t = fraction P s i j t := by
  obtain ⟨h₁,h₂⟩ := h.endpoint_indices hp (marks_of_mem_cut ht)
  simpa only [h₁,h₂] using h.target_eq ht

/-- At most one threshold separates the mass at a boundary from the
number of marks strictly before that boundary, in clock units. -/
theorem skipped_mass (i : ℕ) : |(skipped P s 0 i : ℝ) * s - mass P i| ≤ s := by
  cases i with
  | zero => simpa [skipped] using h.pos.le
  | succ i =>
    rw [h.count_through, mass_succ, Nat.cast_succ]
    obtain ⟨h₁,h₂⟩ := h.level_bounds i
    rw [abs_le]
    constructor <;> linarith only [h₁, h₂, h.nonneg i, h.step i, h.pos]

theorem kept_mass (hij : i ≤ j) :
    |(kept P s i j : ℝ) * s - (mass P j - mass P i)| ≤ 2 * s := by
  have he : (skipped P s 0 i : ℝ) + kept P s i j = (level P s j : ℝ) + 1 := by
    exact_mod_cast (skipped_kept P s hij).trans (h.count_through j)
  obtain ⟨h₁,h₂⟩ := h.level_bounds j
  have h₃ := abs_le.mp (h.skipped_mass i)
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, h.pos, congrArg (· * s) he]

/-- The pointer advances to the last mark in [p,j] (or stays at p).
It cannot pass j, and the uncovered mass before j is less than one spacing. -/
theorem pointer_bounds (hp : p ≤ j) :
    p ≤ last P s p j ∧ last P s p j ≤ j ∧ mass P j - mass P (last P s p j) < s := by
  obtain ⟨h₁,h₂,h₃⟩ := endpoints P s hp
  exact ⟨h₁.trans h₂, h₃, (h.omitted_endpoints hp).2⟩

/-- The charge for skipped marks can be restricted to the disjoint interval
from the incoming pointer to the last skipped mark. -/
theorem skipped_charge (hp : p ≤ i) :
    (skipped P s p i : ℝ) * s ≤
      mass P (last P s p (i - 1)) - mass P p + 2 * s := by
  rcases hp.eq_or_lt with he | he
  · subst i
    have he' : last P s p (p - 1) = p := by
      by_cases hM : (marks P s p (p - 1)).Nonempty
      · obtain ⟨h₁,h₂⟩ := (mem_marks.mp (last_mem hM)).1
        omega
      · simp [last, hM]
    simp [skipped, he', h.pos.le]
  · have he' : skipped P s p i = kept P s p (i - 1) := by
      rw [kept, marks, ← Ico_add_one_right_eq_Icc, Nat.sub_add_cancel (by omega)]
      rfl
    have hp' : p ≤ i - 1 := by omega
    have h₁ := h.level_last hp'
    have h₂ := (h.level_bounds (last P s p (i - 1))).1
    rw [h₁] at h₂
    have h₃ : (skipped P s 0 p : ℝ) + kept P s p (i - 1) = (level P s (i - 1) : ℝ) + 1 := by
      exact_mod_cast (skipped_kept P s hp').trans (h.count_through _)
    rw [he']
    linarith only [h₂, congrArg (· * s) h₃, abs_le.mp (h.skipped_mass p)]

end Valid
end KiwiLean.P5a.ClockCut
