module

public import KiwiLean.P5a.ClockGrid
public import KiwiLean.P5a.ClockVariance

/-! The deterministic error when replacing the difference of two block
clocks by the difference of their martingale increments. -/
@[expose] public section
namespace KiwiLean.P5a

open MeasureTheory Finset
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (S : ℕ → ℝ)

/-- The two endpoint noises of a single cell receive equal weight. -/
noncomputable def cellNoise (a : ℤ) (t : ℕ) : ℝ :=
  (clockNoise μ X (S t - a) (S (t+1) - S t) +
   clockNoise μ X (S t - (a+1 : ℤ)) (S (t+1) - S t)) / 2

/-- Trapezoidal average of the centered increments in a spatial block. -/
noncomputable def blockNoise (B : Finset ℤ) (t : ℕ) : ℝ :=
  𝔼 a ∈ B, cellNoise μ X S a t

/-- On a time interval the error between two cell clocks and their
noises costs at most twice the distance between the cells. -/
theorem cell_noise_comparison (u v : ℤ) (i j : ℕ) :
    |(∑ t ∈ Ico i j, (cellClock (clock μ X) u (S t) - cellClock (clock μ X) v (S t))) -
      (∑ t ∈ Ico i j, (cellNoise μ X S u t - cellNoise μ X S v t))| ≤ 2 * |(u : ℝ) - v| := by
  rcases le_total i j with hij | hji
  · have h₀ := clock_interval_comparison μ X S u v hij
    have h₁ := clock_interval_comparison μ X S (↑(u+1 : ℤ)) (↑(v+1 : ℤ)) hij
    rw [show (↑(u+1 : ℤ) : ℝ) - ↑(v+1 : ℤ) = u - (v : ℝ) by push_cast; ring] at h₁
    simp only [cellClock, cellNoise, sum_sub_distrib, ← sum_div, sum_add_distrib] at h₀ h₁ ⊢
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₀).1, (abs_le.mp h₁).1],
      by linarith only [(abs_le.mp h₀).2, (abs_le.mp h₁).2]⟩
  · rw [Ico_eq_empty_of_le hji, sum_empty, sum_empty, sub_zero, abs_zero]
    positivity

private theorem expect_oscillation {A B : Finset ℤ} {w : ℝ} {f : ℤ → ℝ}
    (hA : A.Nonempty) (hB : B.Nonempty) (h : ∀ u ∈ A, ∀ v ∈ B, |f u - f v| ≤ w) :
    |(𝔼 u ∈ A, f u) - (𝔼 v ∈ B, f v)| ≤ w := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    refine expect_le hA fun u hu => ?_
    rw [← sub_le_iff_le_add']
    exact le_expect hB fun v hv => by linarith only [(abs_sub_le_iff.mp (h u hu v hv)).1]
  · rw [sub_le_iff_le_add]
    refine expect_le hB fun v hv => ?_
    rw [← sub_le_iff_le_add']
    exact le_expect hA fun u hu => by linarith only [(abs_sub_le_iff.mp (h u hu v hv)).2]

variable {A B : Finset ℤ}

/-- Arbitrary blocks, with the error measured by the maximum distance
between their cells. No stopping-time assumption is used. -/
theorem block_noise_comparison {w : ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hw : ∀ u ∈ A, ∀ v ∈ B, |(u : ℝ) - v| ≤ w) (i j : ℕ) :
    |(∑ t ∈ Ico i j, (blockClock (clock μ X) A (S t) - blockClock (clock μ X) B (S t))) -
      (∑ t ∈ Ico i j, (blockNoise μ X S A t - blockNoise μ X S B t))| ≤ 2 * w := by
  unfold blockClock blockNoise
  simp only [sum_sub_distrib, ← expect_sum_comm]
  rw [sub_sub_sub_comm, ← expect_sub_distrib, ← expect_sub_distrib]
  refine expect_oscillation hA hB fun u hu v hv => ?_
  have h := (cell_noise_comparison μ X S u v i j).trans
    (mul_le_mul_of_nonneg_left (hw u hu v hv) (by norm_num : (0 : ℝ) ≤ 2))
  rw [sum_sub_distrib, sum_sub_distrib, sub_sub_sub_comm] at h
  exact h

namespace ClockGrid

variable {r : ℤ} {d m : ℕ}

/-- Two arbitrary subblocks of a common dyadic node. -/
theorem subblock_noise_comparison (p : ClockNode m)
    (hA : A.Nonempty) (hB : B.Nonempty) (ha : A ⊆ block r d p) (hb : B ⊆ block r d p)
    (i j : ℕ) :
    |(∑ t ∈ Ico i j, (blockClock (clock μ X) A (S t) - blockClock (clock μ X) B (S t))) -
      (∑ t ∈ Ico i j, (blockNoise μ X S A t - blockNoise μ X S B t))| ≤ 2 * (width d m : ℝ) := by
  refine block_noise_comparison μ X S hA hB ?_ i j
  intro u hu v hv
  have h₁ := mem_Ico.mp (ha hu)
  have h₂ := mem_Ico.mp (hb hv)
  have hh : |u - v| ≤ (width d m : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  exact_mod_cast hh

/-- The child-parent comparison, valid on any interval, including the
canonical cut determined by the realized path. -/
theorem child_noise_comparison (hm : m < d) (p : ClockNode m) (b : Bool) (i j : ℕ) :
    |(∑ t ∈ Ico i j, (blockClock (clock μ X) (block r d (clockChild p b)) (S t) -
      blockClock (clock μ X) (block r d p) (S t))) -
      (∑ t ∈ Ico i j, (blockNoise μ X S (block r d (clockChild p b)) t -
        blockNoise μ X S (block r d p) t))| ≤ 2 * (width d m : ℝ) :=
  subblock_noise_comparison μ X S p (block_nonempty _ _ _) (block_nonempty _ _ _)
    (child_subset hm p b) (Subset.refl _) i j

end ClockGrid
end KiwiLean.P5a
