module

public import KiwiLean.R404.GridDifferences
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! R404 §5: quantitative first-order consistency on the lattice grid.
The next-next scaled difference controls the remainder quadratically. -/

open Finset

namespace KiwiLean.R404

theorem scaled_grid_taylor {M C B : ℝ} (hM : 0 < M) (hB : 0 ≤ B)
    (j m L : ℕ) (q : ℕ → ℝ)
    (bound : ∀ i ∈ range L, |scaled M C (j+2) q (m+i)| ≤ B) :
    |scaled M C j q (m+L) - scaled M C j q m -
        (L : ℝ) / M * scaled M C (j+1) q m| ≤ B * ((L : ℝ) / M)^2 := by
  let V := scaled M C (j+1) q
  rw [scaled_telescope hM.ne']
  change |(∑ i ∈ range L, V (m+i)) / M - (L : ℝ) / M * V m| ≤ _
  have sub_sum : (∑ i ∈ range L, V (m+i)) / M - (L : ℝ) / M * V m =
      (∑ i ∈ range L, (V (m+i) - V m)) / M := by
    rw [sum_sub_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul]
    ring
  rw [sub_sum, abs_div, abs_of_pos hM]
  have term_bound (i : ℕ) (hi : i ∈ range L) :
      |V (m+i) - V m| ≤ B * (L : ℝ) / M := by
    have hi' := mem_range.mp hi
    have hb (k : ℕ) (hk : k ∈ range i) :
        |scaled M C ((j+1)+1) q (m+k)| ≤ B :=
      bound k (mem_range.mpr ((mem_range.mp hk).trans hi'))
    have b := scaled_grid_lipschitz hM (j+1) m i q hb
    exact b.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi'.le) hB) hM.le)
  calc
    _ ≤ (∑ i ∈ range L, |V (m+i) - V m|) / M :=
      div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) hM.le
    _ ≤ (∑ _i ∈ range L, B * (L : ℝ) / M) / M :=
      div_le_div_of_nonneg_right (sum_le_sum term_bound) hM.le
    _ = _ := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      ring

/-- The same quadratic remainder anchored at the right endpoint. -/
theorem scaled_grid_taylor_right {M C B : ℝ} (hM : 0 < M) (hB : 0 ≤ B)
    (j m L : ℕ) (q : ℕ → ℝ)
    (bound : ∀ i ∈ range L, |scaled M C (j+2) q (m+i)| ≤ B) :
    |scaled M C j q m - scaled M C j q (m+L) -
        (-(L : ℝ) / M) * scaled M C (j+1) q (m+L)| ≤ 2 * B * ((L : ℝ) / M)^2 := by
  let A := scaled M C j q
  let V := scaled M C (j+1) q
  let t : ℝ := (L : ℝ) / M
  have t0 : 0 ≤ t := by dsimp [t]; positivity
  have left : |A (m+L) - A m - t * V m| ≤ B * t^2 :=
    scaled_grid_taylor hM hB j m L q bound
  have changeV : |V (m+L) - V m| ≤ B * t := by
    have h := scaled_grid_lipschitz hM (j+1) m L q bound
    change |V (m+L) - V m| ≤ _
    exact h.trans_eq (by dsimp [t]; ring)
  change |A m - A (m+L) - (-(L : ℝ) / M) * V (m+L)| ≤ 2 * B * t^2
  rw [neg_div]
  change |A m - A (m+L) - -t * V (m+L)| ≤ _
  rw [show A m - A (m+L) - -t * V (m+L) =
    -(A (m+L) - A m - t * V m) + t * (V (m+L) - V m) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_neg, abs_mul, abs_of_nonneg t0]
  have h := add_le_add left (mul_le_mul_of_nonneg_left changeV t0)
  exact h.trans_eq (by ring)

theorem scaled_grid_remainder {M C B : ℝ} (hM : 0 < M) (hB : 0 ≤ B)
    (j m n : ℕ) (q : ℕ → ℝ)
    (bound : ∀ k, min m n ≤ k → k < max m n → |scaled M C (j+2) q k| ≤ B) :
    |scaled M C j q n - scaled M C j q m -
        ((n : ℝ) / M - (m : ℝ) / M) * scaled M C (j+1) q m| ≤
      2 * B * ((n : ℝ) / M - (m : ℝ) / M)^2 := by
  by_cases h : m ≤ n
  · have eq : m + (n-m) = n := by omega
    have step : (n : ℝ) / M - (m : ℝ) / M = ((n-m : ℕ) : ℝ) / M := by
      rw [Nat.cast_sub h, sub_div]
    rw [step]
    have b (i : ℕ) (hi : i ∈ range (n-m)) :
        |scaled M C (j+2) q (m+i)| ≤ B := by
      have hi' := mem_range.mp hi
      apply bound (m+i)
      · rw [min_eq_left h]; omega
      · rw [max_eq_right h]; omega
    have t := scaled_grid_taylor hM hB j m (n-m) q b
    rw [eq] at t
    exact t.trans (by nlinarith [mul_nonneg hB (sq_nonneg (((n-m : ℕ) : ℝ) / M))])
  · have h' : n ≤ m := le_of_lt (lt_of_not_ge h)
    have eq : n + (m-n) = m := by omega
    have step : (n : ℝ) / M - (m : ℝ) / M = -(((m-n : ℕ) : ℝ) / M) := by
      rw [Nat.cast_sub h', sub_div]
      ring
    rw [step, neg_sq]
    have b (i : ℕ) (hi : i ∈ range (m-n)) :
        |scaled M C (j+2) q (n+i)| ≤ B := by
      have hi' := mem_range.mp hi
      apply bound (n+i)
      · rw [min_eq_right h']; omega
      · rw [max_eq_left h']; omega
    have t := scaled_grid_taylor_right hM hB j n (m-n) q b
    rw [eq, neg_div] at t
    exact t

#print axioms scaled_grid_taylor
#print axioms scaled_grid_taylor_right
#print axioms scaled_grid_remainder

end KiwiLean.R404
