module

public import KiwiLean.P5a.PolicyCodeBudget
public import KiwiLean.P5a.UpperTree

/-! The number of records in a sparse tree is controlled by the number
of requested labels and their proportion among all labels. -/
@[expose] public section
namespace KiwiLean.P5a.SparseGrid
open Real Finset

private theorem coarse_records (j : ℕ) :
    (∑ i ∈ range (j+1), (2:ℝ)^i) ≤ 2 * (2:ℝ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [sum_range_succ, pow_succ]
    linarith

theorem sum_node_bound {m k : ℕ} (hk : 0 < k) (hm : k ≤ 2^m)
    (f : ℕ → ℕ) (hf : ∀ i ≤ m, f i ≤ min (2^i) (6*k)) :
    ((∑ i ∈ range (m+1), f i : ℕ) : ℝ) ≤
      12 * k * (1 + log ((2:ℝ)^m / k)) := by
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0:ℝ) < k := by positivity
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hp (by norm_num : (1:ℝ) < 2)
  have hu : (k:ℝ) ≤ 2^m := by exact_mod_cast hm
  have hjm : j ≤ m := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (hj.trans hu)
  have hl := log_le_log hkp hj'.le
  rw [log_pow, Nat.cast_succ] at hl
  have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at ht
  have hcount : ((m-j : ℕ) : ℝ) ≤ 1 + 2 * log ((2:ℝ)^m / k) := by
    rw [Nat.cast_sub hjm, log_div (by positivity) hkp.ne', log_pow]
    by_cases h : j < m
    · have h' : (j:ℝ)+1 ≤ m := by exact_mod_cast h
      nlinarith only [hl, mul_nonneg (sub_nonneg.mpr h')
        (show 0 ≤ log 2 - 1/2 by linarith only [ht])]
    · have := log_nonneg ((one_le_div hkp).mpr hu)
      rw [log_div (by positivity) hkp.ne', log_pow] at this
      linarith only [this, (Nat.cast_le (α := ℝ)).mpr (not_lt.mp h)]
  have he : m+1 = j+1+(m-j) := by omega
  rw [he,sum_range_add,Nat.cast_add,Nat.cast_sum,Nat.cast_sum]
  have hfirst : (∑ i ∈ range (j+1), (f i:ℝ)) ≤ 2*k := by
    refine le_trans (b := ∑ i ∈ range (j+1), (2:ℝ)^i) (sum_le_sum ?_)
      ((coarse_records j).trans (mul_le_mul_of_nonneg_left hj (by norm_num)))
    intro i hi
    have := mem_range.mp hi
    exact_mod_cast (hf i (by omega)).trans (min_le_left _ _)
  have hlast : (∑ i ∈ range (m-j), (f (j+1+i):ℝ)) ≤ (↑(m-j:ℕ):ℝ) * (6 * k) := by
    refine le_trans (b := ∑ _ ∈ range (m-j), (6:ℝ)*k) ?_ (by simp)
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    exact_mod_cast (hf (j+1+i) (by omega)).trans (min_le_right _ _)
  linarith only [hfirst,hlast,hkp,mul_le_mul_of_nonneg_right hcount hkp.le]

end KiwiLean.P5a.SparseGrid
