import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A geometric sum charged only to occupied indices. -/
namespace KiwiLean.P9a.Geometry
open Finset
noncomputable section

variable {δ : ℝ}

private theorem exp_lower (hd : 0 < δ) : 1 + δ/2 ≤ (2:ℝ)^δ := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  have hh : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right hh hd.le]) (Real.add_one_le_exp _)

private theorem next_weight {x y : ℝ} (hd : 0 < δ) (hy : 0 < y)
    (hx : 2*y ≤ x) :
    (1+2/δ) * x^(-δ) ≤ (2/δ) * y^(-δ) := by
  have he : 1+2/δ ≤ (2/δ) * (2:ℝ)^δ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_lower hd) (by positivity : 0 ≤ 2/δ))
    field_simp
    linarith
  have hh := Real.rpow_le_rpow_of_nonpos (by positivity) hx (neg_nonpos.mpr hd.le)
  refine (mul_le_mul he hh (by have := lt_of_lt_of_le (by positivity) hx; positivity)
    (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) hy.le]
  calc
    _ = (2/δ) * ((2:ℝ)^δ * 2^(-δ)) * y^(-δ) := by ring
    _ = _ := by rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one]

private theorem weighted_last (Y : ℕ → ℝ) (hd : 0 < δ) (s : Finset ℕ)
    (h : ∀ i ∈ s, 1 ≤ Y i) (hs : ∀ i j, i < j → 2 * Y j ≤ Y i)
    (he : s.Nonempty) :
    ∃ k ∈ s, ∑ i ∈ s, Y i ^ (-δ) ≤ (1+2/δ) * Y k ^ (-δ) := by
  induction s using Finset.induction_on_max with
  | empty => exact (Finset.not_nonempty_empty he).elim
  | insert a s hlt ih =>
    have hy := h a (mem_insert_self _ _)
    have hpos : 0 < Y a := lt_of_lt_of_le zero_lt_one hy
    refine ⟨a, mem_insert_self _ _, ?_⟩
    rw [sum_insert (fun h ↦ (hlt a h).false), add_mul, one_mul]
    refine add_le_add le_rfl ?_
    rcases s.eq_empty_or_nonempty with hem | hne
    · rw [hem, sum_empty]
      positivity
    obtain ⟨k, hk, hh⟩ := ih (fun i hi ↦ h i (mem_insert_of_mem hi)) hne
    exact hh.trans (next_weight hd hpos (hs k a (hlt k hk)))

theorem dyadic_sum (Y : ℕ → ℝ) (hd : 0 < δ) (s : Finset ℕ)
    (h : ∀ i ∈ s, 1 ≤ Y i) (hs : ∀ i j, i < j → 2 * Y j ≤ Y i) :
    ∑ i ∈ s, Y i ^ (-δ) ≤ 1 + 2/δ := by
  rcases s.eq_empty_or_nonempty with hem | hne
  · rw [hem, sum_empty]
    positivity
  obtain ⟨k, hk, hh⟩ := weighted_last Y hd s h hs hne
  exact hh.trans (mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (h k hk) (by linarith)))

#print axioms dyadic_sum
end
end KiwiLean.P9a.Geometry
