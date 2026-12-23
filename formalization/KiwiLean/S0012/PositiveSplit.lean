import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! No chosen child is named by the rule. The uniform split on the finite
isomorphism-invariant candidate set is mixed with positive uniform noise. -/
noncomputable section
namespace KiwiLean.S0012

def unifSplit (A : Finset ℕ) (i : ℕ) : ℝ :=
  if i ∈ A then (A.card : ℝ)⁻¹ else 0

def noise (n : ℕ) : ℝ := (1/2 : ℝ)^(n+1)

theorem noise_pos (n : ℕ) : 0 < noise n := by unfold noise; positivity

theorem noise_lt_one (n : ℕ) : noise n < 1 := by
  exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega : n + 1 ≠ 0)

def positiveSplit (n : ℕ) (C A : Finset ℕ) (i : ℕ) : ℝ :=
  if A.Nonempty then (1-noise n)*unifSplit A i + noise n*unifSplit C i else unifSplit C i

theorem unifSplit_nonneg (A : Finset ℕ) (i : ℕ) : 0 ≤ unifSplit A i := by
  unfold unifSplit; split <;> positivity

theorem sum_unifSplit (C A : Finset ℕ) (h : A ⊆ C) (hA : A.Nonempty) :
    ∑ i ∈ C, unifSplit A i = 1 := by
  classical
  have he : C.filter (fun i => i ∈ A) = A := by ext i; simp; exact fun hA => h hA
  simp only [unifSplit, ← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast hA.card_pos.ne')

theorem positiveSplit_sum (n : ℕ) (C A : Finset ℕ) (h : A ⊆ C) (hC : C.Nonempty) :
    ∑ i ∈ C, positiveSplit n C A i = 1 := by
  by_cases hA : A.Nonempty
  · simp only [positiveSplit, hA, ite_true, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_unifSplit C A h hA, sum_unifSplit C C (by rfl) hC, mul_one, sub_add_cancel]
  · simpa [positiveSplit,hA] using sum_unifSplit C C (by rfl) hC

theorem positiveSplit_pos (n : ℕ) (C A : Finset ℕ) {i : ℕ} (hi : i ∈ C) :
    0 < positiveSplit n C A i := by
  have hc : 0 < (C.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨i,hi⟩
  have hu : 0 < unifSplit C i := by simpa [unifSplit,hi] using inv_pos.mpr hc
  by_cases h : A.Nonempty
  · simp only [positiveSplit,h,ite_true]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr (noise_lt_one n).le) (unifSplit_nonneg A i))
      (mul_pos (noise_pos n) hu)
  · simpa [positiveSplit,h] using hu

theorem positiveSplit_off (n : ℕ) (C A : Finset ℕ) (h : A ⊆ C) {i : ℕ} (hi : i ∉ C) :
    positiveSplit n C A i = 0 := by
  have ha : i ∉ A := fun x => hi (h x)
  simp [positiveSplit,unifSplit,hi,ha]

/-- At a successful high-degree star, noise cannot increase the candidate
child's transition above the reciprocal candidate count. -/
theorem positiveSplit_le_inv (n : ℕ) (C A : Finset ℕ) (h : A ⊆ C) {i : ℕ} (hi : i ∈ A) :
    positiveSplit n C A i ≤ (A.card:ℝ)⁻¹ := by
  have ha : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨i,hi⟩
  have hc : (A.card:ℝ) ≤ C.card := by exact_mod_cast Finset.card_le_card h
  have hInv : (C.card:ℝ)⁻¹ ≤ (A.card:ℝ)⁻¹ := inv_anti₀ ha hc
  simp only [positiveSplit,show A.Nonempty from ⟨i,hi⟩, ite_true,unifSplit,hi,h hi]
  nlinarith [mul_le_mul_of_nonneg_left hInv (noise_pos n).le]

#print axioms KiwiLean.S0012.positiveSplit_sum
#print axioms KiwiLean.S0012.positiveSplit_pos
#print axioms KiwiLean.S0012.positiveSplit_le_inv
end KiwiLean.S0012
