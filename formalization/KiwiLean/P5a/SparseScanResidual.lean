module

public import KiwiLean.P5a.SparseScan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse mark residuals

With spacing `d * w i` the predicted kept count is the rounded density
divided by `d`, rounded down once more.  The residual requires only the
clock comparison errors and the precision of the density approximation.
-/

@[expose] public section
namespace KiwiLean.P5a.SparseScan

open Finset ClockCut DenseDecode

/-- A real mass over a half-open time interval. -/
noncomputable def interval (Q : ℕ → ℝ) (u v : ℕ) : ℝ := ∑ t ∈ Ico u v, Q t

theorem interval_eq (Q : ℕ → ℝ) {u v : ℕ} (huv : u ≤ v) :
    interval Q u v = mass Q v - mass Q u := sum_Ico_eq_sub Q huv

/-- Error in the mass assigned to a leaf, divided by its width. -/
noncomputable def keepError (P : ℕ → ℕ → ℝ) (w D : ℕ → ℝ) (a b : ℕ → ℕ) (i : ℕ) : ℝ :=
  |interval (P i) (a i) (b i) - w i * D i| / w i

/-- Normalized difference of consecutive parent clocks over the skip charge.
At index zero both clocks are the first clock and this difference vanishes. -/
noncomputable def skipError (P : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (p u : ℕ → ℕ) (i : ℕ) : ℝ :=
  |interval (P i) (p i) (u i) - interval (P (i-1)) (p i) (u i)| / w i

/-- Predicted kept count with common density spacing `d`. -/
noncomputable def predict (d : ℝ) (Dbar : ℕ → ℝ) (i : ℕ) : ℤ := ⌊Dbar i / d⌋

/-- A skip count and the magnitude of the signed error in the kept count. -/
def residual (q : ℕ → ℤ) (l : List (ℕ × ℕ)) (i : ℕ) : ℝ :=
  (entry l i).1 + |((entry l i).2 : ℝ) - q i|

private theorem keep_le {k : ℕ} {d w x D Dbar R : ℝ}
    (hd : 0 < d) (hw : 0 < w) (hD : |D - Dbar| ≤ R)
    (hk : |(k : ℝ) * (d * w) - x| ≤ 2 * (d * w)) :
    |(k : ℝ) - ⌊Dbar / d⌋| ≤ 3 + (R + |x - w * D| / w) / d := by
  have hf := (le_div_iff₀ hd).mp (Int.floor_le (Dbar / d))
  have hf' := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (Dbar / d))
  have h₁ := mul_le_mul_of_nonneg_right hf hw.le
  have h₂ := mul_le_mul_of_nonneg_right hf'.le hw.le
  have h₃ := mul_le_mul_of_nonneg_right (abs_le.mp hD).1 hw.le
  have h₄ := mul_le_mul_of_nonneg_right (abs_le.mp hD).2 hw.le
  rw [← sub_le_iff_le_add', le_div_iff₀ hd, ← sub_le_iff_le_add', le_div_iff₀ hw]
  rcases le_total (⌊Dbar / d⌋ : ℝ) (k : ℝ) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [h₂, h₄, (abs_le.mp hk).2, le_abs_self (x - w * D)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [h₁, h₃, (abs_le.mp hk).1, neg_le_abs (x - w * D), mul_pos hd hw]

variable {P : ℕ → ℕ → ℝ} {w D Dbar : ℕ → ℝ} {a b u : ℕ → ℕ}
    {M i : ℕ} {d R : ℝ}

namespace Valid
variable (v : Valid P (fun i => d * w i) a b M)
include v

theorem keep_residual (hi : i < M) (hd : 0 < d) (hw : 0 < w i)
    (hD : |D i - Dbar i| ≤ R) :
    |(kept (P i) (d * w i) (a i) (b i) : ℝ) - predict d Dbar i| ≤
      3 + (R + keepError P w D a b i) / d := by
  rw [keepError, interval_eq _ (v.bounds i hi)]
  exact keep_le hd hw hD ((v.clock i hi).kept_mass (v.bounds i hi))

theorem skip_residual (hi : i < M) (hd : 0 < d) (hw : 0 < w i)
    (hratio : w (i-1) ≤ 2 * w i)
    (hu : stop P (fun i => d * w i) a b i ≤ u i) (hua : u i ≤ a i) :
    (skipped (P i) (d * w i) (ptr P (fun i => d * w i) b i) (a i) : ℝ) ≤
      4 + skipError P w (ptr P (fun i => d * w i) b) u i / d := by
  cases i with
  | zero => simp [v.zero, ptr, skipped, skipError]
  | succ i =>
    have h₁ := v.skip_charge hi hu
    have h₂ := v.previous_mass hi hua
    have h₃ := mul_le_mul_of_nonneg_left hratio hd.le
    have hpu := (v.ptr_le_stop hi).trans hu
    rw [skipError, interval_eq _ hpu, interval_eq _ hpu, Nat.add_sub_cancel,
      ← sub_le_iff_le_add', le_div_iff₀ hd, le_div_iff₀ hw]
    refine le_trans ?_ (le_abs_self _)
    simp only [Nat.add_sub_cancel] at h₃
    linarith only [h₁, h₂, h₃]

theorem residual_le (hi : i < M) (hd : 0 < d) (hw : 0 < w i)
    (hratio : w (i-1) ≤ 2 * w i) (hD : |D i - Dbar i| ≤ R)
    (hu : stop P (fun i => d * w i) a b i ≤ u i) (hua : u i ≤ a i) :
    residual (predict d Dbar) (records P (fun i => d * w i) a b M) i ≤
      7 + R / d + (keepError P w D a b i +
        skipError P w (ptr P (fun i => d * w i) b) u i) / d := by
  rw [residual, v.matches_records.data i hi]
  exact (add_le_add (v.skip_residual hi hd hw hratio hu hua)
    (v.keep_residual hi hd hw hD)).trans_eq (by ring)

/-- Summed estimate, with either the entire gap or its disjoint part
available as the comparison interval. -/
theorem residual_sum (hd : 0 < d) (hw : ∀ i < M, 0 < w i)
    (hratio : ∀ i, i+1 < M → w i ≤ 2 * w (i+1))
    (hD : ∀ i < M, |D i - Dbar i| ≤ R)
    (hu : ∀ i < M, stop P (fun i => d * w i) a b i ≤ u i) (hua : ∀ i < M, u i ≤ a i) :
    (∑ i ∈ range M, residual (predict d Dbar) (records P (fun i => d * w i) a b M) i) ≤
      M * (7 + R / d) + (∑ i ∈ range M, (keepError P w D a b i +
        skipError P w (ptr P (fun i => d * w i) b) u i)) / d := by
  have hratio' (i : ℕ) (hi : i < M) : w (i-1) ≤ 2 * w i := by
    cases i with
    | zero =>
      rw [Nat.zero_sub]
      linarith only [hw _ hi]
    | succ j => exact hratio j hi
  have h := sum_le_sum (s := range M) fun i hi =>
    let ht := mem_range.mp hi
    v.residual_le ht hd (hw i ht) (hratio' i ht) (hD i ht) (hu i ht) (hua i ht)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h
  simp only [div_eq_mul_inv, ← sum_mul] at h ⊢
  exact h

end Valid

/-- Sparse residual bound at resolution `r`, with an arbitrary common
threshold factor at least one.  Only one direction of the adjacent width
comparison is needed. -/
theorem residual_total {c r : ℝ} (v : Valid P (fun i => c * r * w i) a b M)
    (hc : 1 ≤ c) (hr : 0 < r) (hR : 0 ≤ R) (hw : ∀ i < M, 0 < w i)
    (hratio : ∀ i, i+1 < M → w i ≤ 2 * w (i+1))
    (hD : ∀ i < M, |D i - Dbar i| ≤ R)
    (hu : ∀ i < M, stop P (fun i => c * r * w i) a b i ≤ u i)
    (hua : ∀ i < M, u i ≤ a i) :
    (∑ i ∈ range M, residual (predict (c*r) Dbar)
      (records P (fun i => c * r * w i) a b M) i) ≤
      M * (7 + R / r) + (∑ i ∈ range M, (keepError P w D a b i +
        skipError P w (ptr P (fun i => c * r * w i) b) u i)) / r := by
  have hd := le_mul_of_one_le_left hr.le hc
  refine (v.residual_sum (hr.trans_le hd) hw hratio hD hu hua).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (add_le_add_right
      (div_le_div_of_nonneg_left hR hr hd) _) (Nat.cast_nonneg _)
  · apply div_le_div_of_nonneg_left _ hr hd
    exact sum_nonneg fun i hi => add_nonneg (div_nonneg (abs_nonneg _) (hw i (mem_range.mp hi)).le)
      (div_nonneg (abs_nonneg _) (hw i (mem_range.mp hi)).le)

/-- In particular one may use the whole gap between the incoming pointer
and the assigned interval to measure the clock discrepancy. -/
theorem residual_gaps {c r : ℝ} (v : Valid P (fun i => c * r * w i) a b M)
    (hc : 1 ≤ c) (hr : 0 < r) (hR : 0 ≤ R) (hw : ∀ i < M, 0 < w i)
    (hratio : ∀ i, i+1 < M → w i ≤ 2 * w (i+1))
    (hD : ∀ i < M, |D i - Dbar i| ≤ R) :
    (∑ i ∈ range M, residual (predict (c*r) Dbar)
      (records P (fun i => c * r * w i) a b M) i) ≤
      M * (7 + R / r) + (∑ i ∈ range M, (keepError P w D a b i +
        skipError P w (ptr P (fun i => c * r * w i) b) a i)) / r :=
  residual_total v hc hr hR hw hratio hD (fun _ _ => min_le_right _ _) (fun _ _ => le_rfl)

end KiwiLean.P5a.SparseScan
