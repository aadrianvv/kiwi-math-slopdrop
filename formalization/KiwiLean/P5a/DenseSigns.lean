module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sign selection for realized clock intervals

One Boolean per interval recovers the sum of absolute clock differences
from the corresponding family of signed comparisons. Empty intervals
require no separate convention for the sign.
-/

@[expose] public section
namespace KiwiLean.P5a.DenseSigns

open Finset

abbrev κ (M : ℕ) := Fin M → Bool

variable {M : ℕ} {C : ℝ}

def code (u : κ M) : List Bool := List.ofFn u

theorem code_injective : Function.Injective (code (M := M)) := List.ofFn_injective

@[simp] theorem code_length (u : κ M) : (code u).length = M := List.length_ofFn

/-- Extend the sign word by zero outside the allocated labels. -/
noncomputable def sign (u : κ M) (i : ℕ) : ℝ :=
  if hi : i < M then if u ⟨i, hi⟩ then 1 else -1 else 0

theorem abs_sign (u : κ M) (i : ℕ) (hi : i < M) : |sign u i| = 1 := by
  simp only [sign, dite_eq_left hi]
  split <;> simp

theorem abs_sign_le (u : κ M) : ∀ i < M, |sign u i| ≤ 1 :=
  fun i hi => (abs_sign u i hi).le

/-- Choose the signs after evaluating the interval totals. -/
noncomputable def choose (M : ℕ) (x : ℕ → ℝ) : κ M :=
  fun i => decide (0 ≤ x i)

theorem sign_choose_mul (x : ℕ → ℝ) (i : ℕ) (hi : i < M) :
    sign (choose M x) i * x i = |x i| := by
  by_cases hx : 0 ≤ x i
  · simp [sign, choose, hi, hx, abs_of_nonneg hx]
  · simp [sign, choose, hi, hx, abs_of_neg (lt_of_not_ge hx)]

theorem sum_abs_eq_signed (M : ℕ) (x : ℕ → ℝ) :
    (∑ i ∈ range M, |x i|) = ∑ i ∈ range M, sign (choose M x) i * x i :=
  sum_congr rfl fun i hi => (sign_choose_mul x i (mem_range.mp hi)).symm

theorem sum_abs_le (x : ℕ → ℝ)
    (h : ∀ u : κ M, (∑ i ∈ range M, sign u i * x i) ≤ C) :
    (∑ i ∈ range M, |x i|) ≤ C :=
  (sum_abs_eq_signed M x).trans_le (h _)

theorem sum_abs_Ico_le (a b : ℕ → ℕ) (f : ℕ → ℕ → ℝ)
    (h : ∀ u : κ M, (∑ i ∈ range M, sign u i * ∑ t ∈ Ico (a i) (b i), f i t) ≤ C) :
    (∑ i ∈ range M, |∑ t ∈ Ico (a i) (b i), f i t|) ≤ C :=
  sum_abs_le (fun i => ∑ t ∈ Ico (a i) (b i), f i t) h

theorem sum_abs_Ico_le_of_abs (a b : ℕ → ℕ) (f : ℕ → ℕ → ℝ)
    (h : ∀ u : κ M, |∑ i ∈ range M, sign u i * ∑ t ∈ Ico (a i) (b i), f i t| ≤ C) :
    (∑ i ∈ range M, |∑ t ∈ Ico (a i) (b i), f i t|) ≤ C :=
  sum_abs_Ico_le a b f fun u => (le_abs_self _).trans (h u)

/-- Reversing the endpoints of an oriented interval reverses its sign. -/
theorem sum_abs_oriented_le (a b : ℕ → ℕ) (f : ℕ → ℕ → ℝ)
    (h : ∀ u : κ M, (∑ i ∈ range M, sign u i *
      ((∑ t ∈ Ico (a i) (b i), f i t) - ∑ t ∈ Ico (b i) (a i), f i t)) ≤ C) :
    (∑ i ∈ range M, |∑ t ∈ Ico (min (a i) (b i)) (max (a i) (b i)), f i t|) ≤ C := by
  refine le_trans (le_of_eq ?_) (sum_abs_le _ h)
  refine sum_congr rfl fun i _ => ?_
  rcases le_total (a i) (b i) with hi | hi
  · simp [min_eq_left hi, max_eq_right hi, Ico_eq_empty_of_le hi]
  · simp [min_eq_right hi, max_eq_left hi, Ico_eq_empty_of_le hi]

/-- Two intervals at each label, allowing independent signs on the two
lists and an arbitrary joint bound. -/
theorem sum_abs_two_Ico_le (a b c d : ℕ → ℕ) (f g : ℕ → ℕ → ℝ)
    (h : ∀ u v : κ M, (∑ i ∈ range M,
      (sign u i * (∑ t ∈ Ico (a i) (b i), f i t) +
       sign v i * (∑ t ∈ Ico (c i) (d i), g i t))) ≤ C) :
    (∑ i ∈ range M, (|∑ t ∈ Ico (a i) (b i), f i t| +
      |∑ t ∈ Ico (c i) (d i), g i t|)) ≤ C := by
  simp only [sum_add_distrib] at h ⊢
  rw [sum_abs_eq_signed M (fun i => ∑ t ∈ Ico (a i) (b i), f i t),
    sum_abs_eq_signed M (fun i => ∑ t ∈ Ico (c i) (d i), g i t)]
  exact h _ _

/-- Interleaving two comparisons per label in a single word uses two bits
per label. -/
theorem sum_abs_paired_le (x y : ℕ → ℝ)
    (h : ∀ u : κ (2*M), (∑ i ∈ range M,
      (sign u (2*i) * x i + sign u (2*i+1) * y i)) ≤ C) :
    (∑ i ∈ range M, (|x i| + |y i|)) ≤ C := by
  let z (k : ℕ) := if k % 2 = 0 then x (k / 2) else y (k / 2)
  refine le_trans (le_of_eq ?_) (h (choose (2*M) z))
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have hx : z (2*i) = x i := by
    simp only [z, show 2*i % 2 = 0 by omega, ite_true, show 2*i / 2 = i by omega]
  have hy : z (2*i+1) = y i := by
    simp only [z, show (2*i+1) % 2 ≠ 0 by omega,
      ite_false, show (2*i+1) / 2 = i by omega]
  rw [← hx, ← hy, sign_choose_mul z _ (by omega), sign_choose_mul z _ (by omega)]

theorem sum_abs_paired_Ico_le (a b c d : ℕ → ℕ) (f g : ℕ → ℕ → ℝ)
    (h : ∀ u : κ (2*M), (∑ i ∈ range M,
      (sign u (2*i) * (∑ t ∈ Ico (a i) (b i), f i t) +
       sign u (2*i+1) * (∑ t ∈ Ico (c i) (d i), g i t))) ≤ C) :
    (∑ i ∈ range M, (|∑ t ∈ Ico (a i) (b i), f i t| +
      |∑ t ∈ Ico (c i) (d i), g i t|)) ≤ C :=
  sum_abs_paired_le (fun i => ∑ t ∈ Ico (a i) (b i), f i t)
    (fun i => ∑ t ∈ Ico (c i) (d i), g i t) h

end KiwiLean.P5a.DenseSigns
