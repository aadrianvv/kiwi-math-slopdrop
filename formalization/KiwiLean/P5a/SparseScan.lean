module

public import KiwiLean.P5a.DenseDecodeCorrect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse scans with variable spacing

The successive labels partition a time interval.  The pointer entering a
label is the last boundary observed on the preceding label.  Only the mass
between this pointer and the start of the new interval needs to be skipped.
-/

@[expose] public section
namespace KiwiLean.P5a.SparseScan

open Finset ClockCut DenseDecode

/-- A sequence of adjacent time intervals starting at zero, each with its
own parent clock and mass spacing. -/
structure Valid (P : ℕ → ℕ → ℝ) (s : ℕ → ℝ) (a b : ℕ → ℕ) (M : ℕ) : Prop where
  clock : ∀ i < M, ClockCut.Valid (P i) (s i)
  zero : a 0 = 0
  bounds : ∀ i < M, a i ≤ b i
  next : ∀ i, i + 1 < M → b i = a (i + 1)

noncomputable def ptr (P : ℕ → ℕ → ℝ) (s : ℕ → ℝ) (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => last (P i) (s i) (ptr P s b i) (b i)

noncomputable def records (P : ℕ → ℕ → ℝ) (s : ℕ → ℝ) (a b : ℕ → ℕ) (M : ℕ) :
    List (ℕ × ℕ) :=
  (List.range M).map fun i =>
    (skipped (P i) (s i) (ptr P s b i) (a i), kept (P i) (s i) (a i) (b i))

variable {P : ℕ → ℕ → ℝ} {s : ℕ → ℝ} {a b : ℕ → ℕ} {M i : ℕ}

theorem records_length : (records P s a b M).length = M := by simp [records]

/-- For disjoint skip charges stop at the earlier of the new pointer and
the start of the assigned time interval. -/
noncomputable def stop (P : ℕ → ℕ → ℝ) (s : ℕ → ℝ) (a b : ℕ → ℕ) (i : ℕ) : ℕ :=
  min (ptr P s b (i+1)) (a i)

theorem ptr_mono (P : ℕ → ℕ → ℝ) (s : ℕ → ℝ) (b : ℕ → ℕ) : Monotone (ptr P s b) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [ptr]
  by_cases h : (marks (P i) (s i) (ptr P s b i) (b i)).Nonempty
  · exact (mem_marks.mp (last_mem h)).1.1
  · simp [last, h]

theorem stop_order {j : ℕ} (hij : i < j) : stop P s a b i ≤ ptr P s b j :=
  (min_le_left _ _).trans (ptr_mono P s b hij)

namespace Valid

variable (v : Valid P s a b M)
include v

theorem ptr_le (hi : i < M) : ptr P s b i ≤ a i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hi' : i < M := by omega
    rw [← v.next i hi, ptr]
    exact ((v.clock i hi').pointer_bounds ((ih hi').trans (v.bounds i hi'))).2.1

theorem matches_records :
    Matches P s (records P s a b M) a b (ptr P s b) M where
  clock := v.clock
  bounds i hi := ⟨v.ptr_le hi, v.bounds i hi⟩
  zero := rfl
  step _ _ := rfl
  data i hi := by simp [entry, records, List.getElem?_range hi]

theorem ptr_le_stop (hi : i < M) : ptr P s b i ≤ stop P s a b i :=
  le_min (ptr_mono P s b (Nat.le_succ _)) (v.ptr_le hi)

/-- The interval charged for skips can end at any boundary between `stop`
and the beginning of the assigned interval. -/
theorem skip_charge (hi : i < M) {u : ℕ} (hu : stop P s a b i ≤ u) :
    (skipped (P i) (s i) (ptr P s b i) (a i) : ℝ) * s i ≤
      mass (P i) u - mass (P i) (ptr P s b i) + 2 * s i := by
  have h := v.clock i hi
  refine (h.skipped_charge (v.ptr_le hi)).trans ?_
  apply add_le_add_left
  apply sub_le_sub_right
  apply h.mass_mono
  apply le_trans _ hu
  rw [stop, ptr]
  by_cases hm : (marks (P i) (s i) (ptr P s b i) (a i - 1)).Nonempty
  · obtain ⟨⟨hp, ha⟩, hmark⟩ := mem_marks.mp (last_mem hm)
    have ha' := ha.trans (Nat.sub_le _ _)
    exact le_min (le_last (mem_marks.mpr ⟨⟨hp, ha'.trans (v.bounds i hi)⟩, hmark⟩)) ha'
  · rw [last, dite_eq_right hm]
    exact v.ptr_le_stop hi

theorem previous_mass (hi : i + 1 < M) {u : ℕ} (hu : u ≤ a (i+1)) :
    mass (P i) u - mass (P i) (ptr P s b (i+1)) ≤ s i := by
  have hi' : i < M := by omega
  have h := v.clock i hi'
  have h₁ := h.mass_mono (hu.trans_eq (v.next i hi).symm)
  have h₂ := (h.pointer_bounds ((v.ptr_le hi').trans (v.bounds i hi'))).2.2
  rw [ptr]
  linarith only [h₁, h₂]

end Valid
end KiwiLean.P5a.SparseScan
