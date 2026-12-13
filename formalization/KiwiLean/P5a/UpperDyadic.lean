module

public import KiwiLean.P5a.UpperTree

/-! # Dyadic comparison costs

The main sparse sum (12) and the precision refinement sum (13) in
`supporting/sharpwalk/upper.md`. All sums are finite and the estimates
are independent of the number of groups. -/

@[expose] public section

namespace KiwiLean.P5a
open Finset Real

private theorem entropy_bound {p : ℝ} (hp : 0 ≤ p) :
    p * (1 + log (1 / p)) ≤ 8 * p ^ (7 / 8 : ℝ) := by
  rcases hp.eq_or_lt with h | h
  · simp [← h]
  have h₁ := log_le_sub_one_of_pos (rpow_pos_of_pos h (-1 / 8))
  rw [log_rpow h] at h₁
  have h₂ : p * p ^ (-1 / 8 : ℝ) = p ^ (7 / 8 : ℝ) := by
    rw [show (7 / 8 : ℝ) = 1 + -1 / 8 by norm_num, rpow_add h, Real.rpow_one]
  rw [one_div, log_inv]
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hp, hp]

private theorem log_factor_bound {A : ℝ} (hA : 1 ≤ A) :
    √(1 + log A) ≤ 2 * A ^ (1 / 6 : ℝ) := by
  have ha := zero_lt_one.trans_le hA
  have h := log_le_sub_one_of_pos (rpow_pos_of_pos ha (1 / 3))
  rw [log_rpow ha] at h
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, ← rpow_mul_natCast ha.le, show (1 / 6 : ℝ) * ↑(2 : ℕ) = 1 / 3 by norm_num]
  linarith only [h, rpow_pos_of_pos ha (1 / 3)]

private theorem dyadic_cost_bound {A C p : ℝ} (j : ℕ) (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hp : 0 ≤ p) (hp' : p ≤ C * A ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ j) ^ (-2 / 3 : ℝ)) :
    √(1 + log A) * (√((2 : ℝ) ^ j) * p * (1 + log (1 / p))) ≤
      16 * C ^ (7 / 8 : ℝ) * √A * ((2 : ℝ) ^ (-1 / 12 : ℝ)) ^ j := by
  have ha := zero_lt_one.trans_le hA
  have hc := (entropy_bound hp).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hp hp' (show (0 : ℝ) ≤ 7 / 8 by norm_num)) (by norm_num))
  rw [mul_assoc (√((2 : ℝ) ^ j))]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc (sqrt_nonneg _)) (sqrt_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_right (log_factor_bound hA) (by positivity))
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC (by positivity),
    ← Real.rpow_mul ha.le, ← Real.rpow_mul (show (0 : ℝ) ≤ 2 ^ j by positivity),
    sqrt_eq_rpow, sqrt_eq_rpow]
  have h₁ : A ^ (1 / 6 : ℝ) * A ^ ((1 / 3 : ℝ) * (7 / 8)) ≤ A ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add ha]
    exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have h₂ : ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ ((-2 / 3 : ℝ) * (7 / 8)) =
      ((2 : ℝ) ^ (-1 / 12 : ℝ)) ^ j := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast_mul (by norm_num),
      ← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    ring
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ 16 * C ^ (7 / 8 : ℝ) * (((2 : ℝ) ^ (-1 / 12 : ℝ)) ^ j) by positivity)
  rw [← h₂] at h₃ ⊢
  linarith only [h₃]

/-- The sparse main sum in (12) using just the group-size estimate (11).
Empty groups can be assigned p = 0. -/
theorem dyadic_comparison_sum {A C : ℝ} {p : ℕ → ℝ} {n : ℕ}
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hp : ∀ j < n, 0 ≤ p j)
    (hsize : ∀ j < n, p j ≤ C * A ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ j) ^ (-2 / 3 : ℝ)) :
    √(1 + log A) * (∑ j ∈ range n, √((2 : ℝ) ^ j) * p j * (1 + log (1 / p j))) ≤
      16 * C ^ (7 / 8 : ℝ) / (1 - (2 : ℝ) ^ (-1 / 12 : ℝ)) * √A := by
  rw [mul_sum]
  apply le_trans (sum_le_sum fun i hi =>
    dyadic_cost_bound i hA hC (hp i (mem_range.mp hi)) (hsize i (mem_range.mp hi)))
  let r := (2 : ℝ) ^ (-1 / 12 : ℝ)
  have hr : r < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hg : (∑ i ∈ range n, r ^ i) ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr.ne, ← neg_div_neg_eq (r ^ n - 1), neg_sub, neg_sub,
      div_le_div_iff_of_pos_right (sub_pos.mpr hr)]
    exact sub_le_self _ (by unfold r; positivity)
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left hg (by positivity))
  unfold r
  exact le_of_eq (by ring)

private theorem refinement_series (n : ℕ) :
    (∑ j ∈ range n, ((j : ℝ) + 1) * (3 / 4 : ℝ) ^ j) ≤ 16 := by
  let f (j : ℕ) := (4 * (j : ℝ) + 16) * (3 / 4 : ℝ) ^ j
  calc
    _ = ∑ j ∈ range n, (f j - f (j + 1)) := by
      refine sum_congr rfl fun j _ => ?_
      unfold f
      rw [pow_succ, Nat.cast_succ]
      ring
    _ = 16 - f n := by rw [sum_range_sub']; simp [f]
    _ ≤ 16 := sub_le_self _ (by unfold f; positivity)

private theorem refinement_term {A B K : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    {j n : ℕ} (hj : j < n) :
    √((B + K ^ 2 * (1 / 2 : ℝ) ^ j + 1) * (1 + j + log A)) + (1 + j + log A) ≤
      (√(B + 1) + 1) * (1 + n + log A) +
      K * √A * (((j : ℝ) + 1) * (3 / 4 : ℝ) ^ j) := by
  let V := 1 + (j : ℝ) + log A
  have hlog := Real.log_nonneg hA
  have ha := zero_lt_one.trans_le hA
  have hv : 1 ≤ V := by unfold V; linarith
  have hv₀ := zero_le_one.trans hv
  have hv₁ : √V ≤ 1 + (n : ℝ) + log A := by
    have hv₂ : √V ≤ V := sqrt_le_iff.mpr ⟨hv₀, by nlinarith⟩
    exact hv₂.trans (by unfold V; linarith only [Nat.cast_lt (α := ℝ) |>.mpr hj])
  have hv₂ : √V ≤ ((j : ℝ) + 1) * √A := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt ha.le]
    have h₂ := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (α := ℝ) j)
    have h₃ := mul_nonneg (sq_nonneg (j : ℝ)) ha.le
    unfold V
    linarith only [Real.log_le_sub_one_of_pos ha, h₂, h₃, Nat.cast_nonneg (α := ℝ) j]
  have hhalf : (1 / 2 : ℝ) ^ j ≤ ((3 / 4 : ℝ) ^ j) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
  have hs : √(B + K ^ 2 * (1 / 2 : ℝ) ^ j + 1) ≤ √(B + 1) + K * (3 / 4 : ℝ) ^ j := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [add_sq, sq_sqrt (by positivity), mul_pow]
    have h₁ := mul_le_mul_of_nonneg_left hhalf (sq_nonneg K)
    have h₂ : 0 ≤ 2 * √(B + 1) * (K * (3 / 4 : ℝ) ^ j) := by positivity
    linarith only [h₁, h₂]
  rw [Real.sqrt_mul (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_right hs (sqrt_nonneg V)
  have h₂ := mul_le_mul_of_nonneg_left hv₁ (sqrt_nonneg (B + 1))
  have h₃ := mul_le_mul_of_nonneg_left hv₂ (show 0 ≤ K * (3 / 4 : ℝ) ^ j by positivity)
  have h₄ : V ≤ 1 + (n : ℝ) + log A := by
    unfold V
    linarith only [(Nat.cast_lt (α := ℝ)).mpr hj]
  change _ * √V + V ≤ _
  linarith only [h₁, h₂, h₃, h₄]

/-- The refinement cost (13), with R = K². The only scale separation
needed is that the additive errors over n refinements fit within K. -/
theorem refinement_sum {A B K : ℝ} {n : ℕ}
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hsmall : (n : ℝ) * ((√(B + 1) + 1) * (1 + n + log A)) ≤ K) :
    (∑ j ∈ range n, (√((B + K ^ 2 * (1 / 2 : ℝ) ^ j + 1) * (1 + j + log A)) +
      (1 + j + log A))) ≤ 17 * K * √A := by
  apply le_trans (sum_le_sum fun j hj => refinement_term hA hB hK (mem_range.mp hj))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_range, ← mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left (refinement_series n)
    (mul_nonneg hK (sqrt_nonneg A))
  have h₂ := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hA) hK
  linarith only [h₁, h₂, hsmall]

open scoped BigOperators

/-- Combined (6)–(7), (11)–(12) on the tree. The fractions are computed
from the selected parent groups. No hypothesis about their sizes is needed. -/
theorem tree_comparison_sum {D : ClockTree} {ρ : ℝ} {m n : ℕ}
    (hρ : 0 < ρ) (hD : ∀ k p, 0 ≤ D k p) (hm : ∀ k, (𝔼 p, D k p) ≤ ρ)
    {S : ℕ → Finset (ClockNode m)}
    (hS : ∀ j < n, ∀ p ∈ S j, ∃ b, (2 : ℝ) ^ j ≤ 1 +
      |D (m + 1) (clockChild p b) - D m p| / ρ ^ (2 / 3 : ℝ)) :
    let A := codingFactor (ρ ^ (1 / 3 : ℝ)) (levelLoss ρ D) m
    let p := fun j => ((S j).card : ℝ) / Fintype.card (ClockNode m)
    let C := 2 + 4 * ((3 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ))
    √(1 + log A) * (∑ j ∈ range n, √((2 : ℝ) ^ j) * p j * (1 + log (1 / p j))) ≤
      16 * C ^ (7 / 8 : ℝ) / (1 - (2 : ℝ) ^ (-1 / 12 : ℝ)) * √A := by
  intro A p C
  have hA : 1 ≤ A := le_add_of_nonneg_right
    (div_nonneg (lossHistory_nonneg fun i _ => (levelLoss_bounds hρ hD hm i).1)
      (by positivity))
  apply dyadic_comparison_sum hA (by unfold C; positivity) (fun j _ => by unfold p; positivity)
  exact fun j hj => imbalance_group_size hρ hD hm (by positivity) (hS j hj)

end KiwiLean.P5a
