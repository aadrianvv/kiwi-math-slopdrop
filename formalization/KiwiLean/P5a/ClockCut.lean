module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Canonical cuts of a bounded clock

The clock at a boundary t sums increments strictly before t. We mark zero
and the first boundary after reaching each successive multiple of s.
The realized interval may be chosen after observing the entire path. -/

@[expose] public section
namespace KiwiLean.P5a.ClockCut
open Finset

/-- Assumptions on the clock and the mass between thresholds. -/
structure Valid (P : ℕ → ℝ) (s : ℝ) : Prop where
  pos : 0 < s
  nonneg : ∀ t, 0 ≤ P t
  step : ∀ t, P t ≤ s / 2

noncomputable def mass (P : ℕ → ℝ) (i : ℕ) : ℝ := ∑ t ∈ range i, P t
noncomputable def level (P : ℕ → ℝ) (s : ℝ) (i : ℕ) : ℕ := ⌊mass P i / s⌋₊

def mark (P : ℕ → ℝ) (s : ℝ) (t : ℕ) : Prop :=
  t = 0 ∨ level P s (t - 1) < level P s t

open Classical in
noncomputable def marks (P : ℕ → ℝ) (s : ℝ) (i j : ℕ) : Finset ℕ :=
  (Icc i j).filter (mark P s)

/-- Both endpoints default to i when no mark lies in the closure. -/
noncomputable def first (P : ℕ → ℝ) (s : ℝ) (i j : ℕ) : ℕ :=
  if h : (marks P s i j).Nonempty then (marks P s i j).min' h else i

noncomputable def last (P : ℕ → ℝ) (s : ℝ) (i j : ℕ) : ℕ :=
  if h : (marks P s i j).Nonempty then (marks P s i j).max' h else i

noncomputable def cut (P : ℕ → ℝ) (s : ℝ) (i j : ℕ) : Finset ℕ :=
  Ico (first P s i j) (last P s i j)

variable {P : ℕ → ℝ} {s : ℝ} {i j t : ℕ}

@[simp] theorem mass_zero (P : ℕ → ℝ) : mass P 0 = 0 := by simp [mass]
theorem mass_succ (P : ℕ → ℝ) (i : ℕ) : mass P (i + 1) = mass P i + P i := sum_range_succ P i

@[simp] theorem mark_zero (P : ℕ → ℝ) (s : ℝ) : mark P s 0 := .inl rfl
@[simp] theorem mark_succ : mark P s (t + 1) ↔ level P s t < level P s (t + 1) := by
  simp [mark]

@[simp] theorem mem_marks : t ∈ marks P s i j ↔ (i ≤ t ∧ t ≤ j) ∧ mark P s t := by
  simp [marks]

theorem first_mem (h : (marks P s i j).Nonempty) : first P s i j ∈ marks P s i j := by
  rw [first, dite_eq_left h]
  exact min'_mem _ _

theorem last_mem (h : (marks P s i j).Nonempty) : last P s i j ∈ marks P s i j := by
  rw [last, dite_eq_left h]
  exact max'_mem _ _

theorem first_le (ht : t ∈ marks P s i j) : first P s i j ≤ t := by
  rw [first, dite_eq_left (show (marks P s i j).Nonempty from ⟨t, ht⟩)]
  exact min'_le _ _ ht

theorem le_last (ht : t ∈ marks P s i j) : t ≤ last P s i j := by
  rw [last, dite_eq_left (show (marks P s i j).Nonempty from ⟨t, ht⟩)]
  exact le_max' _ _ ht

theorem endpoints (P : ℕ → ℝ) (s : ℝ) (hij : i ≤ j) :
    i ≤ first P s i j ∧ first P s i j ≤ last P s i j ∧ last P s i j ≤ j := by
  by_cases h : (marks P s i j).Nonempty
  · exact ⟨(mem_marks.mp (first_mem h)).1.1, first_le (last_mem h),
      (mem_marks.mp (last_mem h)).1.2⟩
  · simp [first, last, h, hij]

theorem cut_subset (P : ℕ → ℝ) (s : ℝ) (i j : ℕ) : cut P s i j ⊆ Ico i j := by
  intro t ht
  obtain ⟨ht₁, ht₂⟩ := mem_Ico.mp ht
  by_cases h : (marks P s i j).Nonempty
  · exact mem_Ico.mpr ⟨(mem_marks.mp (first_mem h)).1.1.trans ht₁,
      ht₂.trans_le (mem_marks.mp (last_mem h)).1.2⟩
  · simp [first, last, h] at ht₁ ht₂
    omega

theorem marks_of_mem_cut (ht : t ∈ cut P s i j) : (marks P s i j).Nonempty := by
  by_contra h
  simp [cut, first, last, h] at ht

namespace Valid
variable (v : Valid P s)
include v

theorem mass_mono : Monotone (mass P) := monotone_nat_of_le_succ fun t => by
  rw [mass_succ]
  exact le_add_of_nonneg_right (v.nonneg t)

theorem level_mono : Monotone (level P s) :=
  fun _ _ h => Nat.floor_mono (div_le_div_of_nonneg_right (v.mass_mono h) v.pos.le)

theorem level_bounds (i : ℕ) : level P s i * s ≤ mass P i ∧
    mass P i < ((level P s i : ℝ) + 1) * s := by
  have hm : 0 ≤ mass P i := sum_nonneg fun t _ => v.nonneg t
  exact ⟨(le_div_iff₀ v.pos).mp (Nat.floor_le (div_nonneg hm v.pos.le)),
    (div_lt_iff₀ v.pos).mp (Nat.lt_floor_add_one _)⟩

theorem level_before_mark (ht : mark P s t) (hi : i < t) : level P s i < level P s t :=
  lt_of_le_of_lt (v.level_mono (show i ≤ t - 1 by omega)) (ht.resolve_left (by omega))

theorem mark_unique (hi : mark P s i) (hj : mark P s j)
    (he : level P s i = level P s j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact ((v.level_before_mark hj h).ne he).elim
  · exact h
  · exact ((v.level_before_mark hi h).ne he.symm).elim

theorem mark_overshoot (ht : mark P s t) : mass P t < level P s t * s + s / 2 := by
  cases t with
  | zero => simp [level, half_pos v.pos]
  | succ t =>
    have h : (level P s t : ℝ) + 1 ≤ level P s (t + 1) := by
      exact_mod_cast mark_succ.mp ht
    rw [mass_succ]
    linarith only [(v.level_bounds t).2, mul_le_mul_of_nonneg_right h v.pos.le, v.step t]

/-- No threshold can be skipped by a single increment. -/
theorem level_step (t : ℕ) : level P s (t + 1) ≤ level P s t + 1 := by
  by_contra! h
  have h₁ : (level P s t : ℝ) + 1 + 1 ≤ level P s (t + 1) := by exact_mod_cast h
  have h₂ := (v.level_bounds (t + 1)).1
  rw [mass_succ] at h₂
  linarith only [mul_le_mul_of_nonneg_right h₁ v.pos.le, h₂, (v.level_bounds t).2, v.step t, v.pos]

theorem level_no_mark (hij : i ≤ j) (hn : ∀ t, i < t → t ≤ j → ¬mark P s t) :
    level P s j = level P s i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have h := hn (j+1) (by omega) le_rfl
    rw [mark_succ] at h
    exact (le_antisymm (not_lt.mp h) (v.level_mono (Nat.le_succ j))).trans
      (ih fun t h₁ h₂ => hn t h₁ (by omega))

theorem level_last (hij : i ≤ j) : level P s (last P s i j) = level P s j := by
  obtain ⟨h₁, h₂, h₃⟩ := endpoints P s hij
  apply (v.level_no_mark h₃ _).symm
  intro t ht hj hm
  exact ht.not_ge (le_last (mem_marks.mpr ⟨⟨by omega, hj⟩, hm⟩))

theorem level_first_le (hij : i ≤ j) : level P s (first P s i j) ≤ level P s i + 1 := by
  obtain ⟨h₁, h₂, h₃⟩ := endpoints P s hij
  rcases h₁.eq_or_lt with he | he
  · rw [← he]; exact Nat.le_succ _
  have heq : level P s (first P s i j - 1) = level P s i := by
    refine v.level_no_mark (by omega) ?_
    intro t ht hj hm
    have : first P s i j ≤ t := first_le (mem_marks.mpr ⟨⟨ht.le, by omega⟩, hm⟩)
    omega
  have h := v.level_step (first P s i j - 1)
  rwa [Nat.sub_add_cancel (by omega), heq] at h

theorem omitted_endpoints (hij : i ≤ j) :
    mass P (first P s i j) - mass P i < 2 * s ∧
    mass P j - mass P (last P s i j) < s := by
  have h₁ : (level P s (first P s i j) : ℝ) ≤ level P s i + (1 : ℝ) := by
    exact_mod_cast v.level_first_le hij
  have h₂ := (v.level_bounds (last P s i j)).1
  rw [v.level_last hij] at h₂
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h₁ v.pos.le, (v.level_bounds i).1,
      (v.level_bounds (first P s i j)).2]
  · linarith only [h₂, (v.level_bounds j).2]

theorem lost_mass_diff (hij : i ≤ j) :
    mass P j - mass P i - (mass P (last P s i j) - mass P (first P s i j)) < 3 * s := by
  obtain ⟨h₁, h₂⟩ := v.omitted_endpoints hij
  linarith only [h₁, h₂]

/-- Canonical-cut estimate (3), including intervals with fewer than two marks. -/
theorem lost_mass (i j : ℕ) : ∑ t ∈ Ico i j \ cut P s i j, P t ≤ 4 * s := by
  rcases le_total i j with h | h
  · rw [sum_sdiff_eq_sub (cut_subset P s i j), sum_Ico_eq_sub P h, cut,
      sum_Ico_eq_sub P (endpoints P s h).2.1]
    exact (v.lost_mass_diff h).le.trans (by linarith only [v.pos])
  · rw [Ico_eq_empty_of_le h, empty_sdiff, sum_empty]
    exact mul_nonneg (by norm_num) v.pos.le

end Valid
end KiwiLean.P5a.ClockCut
