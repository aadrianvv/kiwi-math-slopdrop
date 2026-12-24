module

public import KiwiLean.P5a.ClockCut

/-! # Moving targets on canonical cuts

On the retained half-open interval the level of the final mark has not
yet been reached. Thus the fraction is already in [0,1), even before
clipping. The loss estimate is stated after multiplying by the true mass
so that it needs no lower bound on that mass. -/

@[expose] public section
namespace KiwiLean.P5a.ClockCut
open Finset

/-- Number of threshold spacings between the endpoint marks. -/
noncomputable def spacings (P : ℕ → ℝ) (s : ℝ) (i j : ℕ) : ℕ :=
  level P s (last P s i j) - level P s (first P s i j)

noncomputable def nominal (P : ℕ → ℝ) (s : ℝ) (i j : ℕ) : ℝ :=
  spacings P s i j * s

noncomputable def clip (x : ℝ) : ℝ := max 0 (min 1 x)

/-- Fraction of the width traversed using the mass observed strictly before t. -/
noncomputable def fraction (P : ℕ → ℝ) (s : ℝ) (i j t : ℕ) : ℝ :=
  clip ((mass P t - mass P (first P s i j)) / nominal P s i j)

variable {P : ℕ → ℝ} {s : ℝ} {i j t : ℕ}

theorem fraction_bounds (P : ℕ → ℝ) (s : ℝ) (i j t : ℕ) :
    0 ≤ fraction P s i j t ∧ fraction P s i j t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

namespace Valid
variable (v : Valid P s)
include v

theorem fraction_mono (i j : ℕ) : Monotone (fraction P s i j) := by
  intro u t hut
  have hs : 0 ≤ nominal P s i j := mul_nonneg (Nat.cast_nonneg _) v.pos.le
  exact max_le_max le_rfl (min_le_min le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub_right (v.mass_mono hut) _) hs))

theorem nominal_eq (hij : i ≤ j) :
    nominal P s i j =
      ((level P s j : ℝ) - level P s (first P s i j)) * s := by
  rw [nominal, spacings, Nat.cast_sub (v.level_mono (endpoints P s hij).2.1), v.level_last hij]

theorem nominal_error (hij : i ≤ j) :
    |mass P j - mass P i - nominal P s i j| ≤ 2 * s := by
  rw [v.nominal_eq hij]
  have h₁ : (level P s (first P s i j) : ℝ) ≤ level P s i + (1 : ℝ) := by
    exact_mod_cast v.level_first_le hij
  have h₂ : (level P s i : ℝ) ≤ level P s (first P s i j) :=
    Nat.cast_le.mpr (v.level_mono (endpoints P s hij).1)
  rw [abs_le]
  constructor
  · linarith only [(v.level_bounds j).1, (v.level_bounds i).2, v.pos,
      mul_le_mul_of_nonneg_right h₂ v.pos.le]
  · linarith only [(v.level_bounds j).2, (v.level_bounds i).1,
      mul_le_mul_of_nonneg_right h₁ v.pos.le]

theorem mass_lt_nominal (ht : t ∈ cut P s i j) :
    mass P t - mass P (first P s i j) < nominal P s i j := by
  have h₁ := v.level_before_mark (mem_marks.mp (last_mem (marks_of_mem_cut ht))).2
    (mem_Ico.mp ht).2
  have h₂ : (level P s t : ℝ) + 1 ≤ level P s (last P s i j) := by exact_mod_cast h₁
  have hij := (mem_Ico.mp (cut_subset P s i j ht)).1.trans
    (mem_Ico.mp (cut_subset P s i j ht)).2.le
  rw [v.level_last hij] at h₂
  rw [v.nominal_eq hij]
  linarith only [(v.level_bounds t).2, (v.level_bounds (first P s i j)).1,
    mul_le_mul_of_nonneg_right h₂ v.pos.le]

theorem fraction_exact (ht : t ∈ cut P s i j) :
    nominal P s i j * fraction P s i j t = mass P t - mass P (first P s i j) := by
  have h₁ := sub_nonneg.mpr (v.mass_mono (mem_Ico.mp ht).1)
  have h₂ := v.mass_lt_nominal ht
  have h₃ := h₁.trans_lt h₂
  rw [fraction, clip, min_eq_right ((div_le_one h₃).mpr h₂.le),
    max_eq_right (div_nonneg h₁ h₃.le), mul_div_cancel₀ _ h₃.ne']

/-- Comparison with the ideal elapsed fraction, cleared of denominators. -/
theorem fraction_error (ht : t ∈ cut P s i j) :
    |(mass P j - mass P i) * fraction P s i j t - (mass P t - mass P i)| ≤ 4 * s := by
  have hij := (mem_Ico.mp (cut_subset P s i j ht)).1.trans
    (mem_Ico.mp (cut_subset P s i j ht)).2.le
  have h₁ := v.mass_mono (endpoints P s hij).1
  have h₂ := (v.omitted_endpoints hij).1
  have h₃ := v.fraction_exact ht
  obtain ⟨hf, hf'⟩ := fraction_bounds P s i j t
  have h₄ := mul_le_mul (v.nominal_error hij) hf' hf (mul_nonneg (by norm_num) v.pos.le)
  rw [← abs_of_nonneg hf, ← abs_mul, mul_one] at h₄
  rw [abs_le] at h₄ ⊢
  constructor <;> linarith only [h₁, h₂, h₃, h₄, v.pos]

/-- Replacing the clock costs its errors on the entire interval and
on the elapsed prefix. This also allows an arbitrary reference mass. -/
theorem reference_error (ht : t ∈ cut P s i j) (M X : ℝ) :
    |M * fraction P s i j t - X| ≤ 4 * s +
      |M - (mass P j - mass P i)| + |X - (mass P t - mass P i)| := by
  have h₁ := abs_le.mp (v.fraction_error ht)
  obtain ⟨hf, hf'⟩ := fraction_bounds P s i j t
  have h₂ := mul_le_mul_of_nonneg_left hf' (abs_nonneg (M - (mass P j - mass P i)))
  rw [← abs_of_nonneg hf, ← abs_mul, mul_one] at h₂
  have h₃ := abs_le.mp (le_refl |X - (mass P t - mass P i)|)
  rw [abs_le] at h₂ ⊢
  constructor <;> linarith only [h₁, h₂, h₃]

end Valid
end KiwiLean.P5a.ClockCut
