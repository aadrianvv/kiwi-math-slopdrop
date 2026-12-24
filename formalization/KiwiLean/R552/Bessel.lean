import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# Modified Bessel ratios for the fixed-block matching limit

Here `bessel l t` denotes `I_l(2t)`. No special-function asymptotics
are needed: shifting one factorial and taking the tangent line to the
reciprocal gives the comparison of successive orders.
-/

set_option autoImplicit false
noncomputable section

open Filter Finset
open scoped Nat Topology
namespace KiwiLean.R552.Profile

def term (t : ℝ) (j : ℕ) : ℝ := t ^ j / (j ! : ℝ)

def bessel (l : ℕ) (t : ℝ) : ℝ :=
  ∑' j, term t j * term t (j + l)

variable {t : ℝ} (ht : 0 < t)
include ht

lemma term_pos (j : ℕ) : 0 < term t j := by
  unfold term
  positivity

lemma bessel_sum (l : ℕ) : HasSum (fun j => term t j * term t (j+l)) (bessel l t) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun j => (mul_pos (term_pos ht j) (term_pos ht _)).le)
    (fun j => mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp t ht.le (j+l))
      (term_pos ht j).le) ((Real.summable_pow_div_factorial t).mul_right _)

lemma bessel_pos (l : ℕ) : 0 < bessel l t :=
  lt_of_lt_of_le (mul_pos (term_pos ht 0) (term_pos ht (0+l)))
    ((bessel_sum ht l).summable.le_tsum 0 fun j _ =>
      (mul_pos (term_pos ht j) (term_pos ht (j+l))).le)

lemma bessel_le (l : ℕ) : bessel l t ≤ bessel 0 t := by
  have hs : Summable (fun j => term t j * term t j) := by
    simpa using (bessel_sum ht 0).summable
  have hs' : Summable (fun j => term t (j+l) * term t (j+l)) :=
    hs.comp_injective (i := fun j => j+l) (fun _ _ h => Nat.add_right_cancel h)
  have he : (∑' j, term t (j+l) * term t (j+l)) ≤ bessel 0 t := by
    simp only [bessel, Nat.add_zero]
    exact hs'.tsum_le_tsum_of_inj (fun j => j+l) (fun _ _ h => Nat.add_right_cancel h)
      (fun _ _ => mul_self_nonneg _) (fun _ => le_rfl) hs
  have h : 2 * bessel l t ≤ bessel 0 t + (∑' j, term t (j+l) * term t (j+l)) := by
    apply hasSum_le _ ((bessel_sum ht l).mul_left 2) ((bessel_sum ht 0).add hs'.hasSum)
    intro j
    simp only [Nat.add_zero]
    nlinarith [sq_nonneg (term t j - term t (j+l))]
  linarith

omit ht in
private lemma term_succ (j : ℕ) : (j+1 : ℝ) * term t (j+1) = t * term t j := by
  simp only [term, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

private lemma first_moment (l : ℕ) :
    HasSum (fun j : ℕ => j * (term t j * term t (j+l))) (t * bessel (l+1) t) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [sum_range_one, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one]
  convert (bessel_sum ht (l+1)).mul_left t using 1
  funext j
  rw [← mul_assoc, term_succ, mul_assoc, show j + 1 + l = j + (l+1) by omega]

/-- Lower bound obtained by summing
`(2t - j - l - 1) ≤ t²/(j+l+1)` against the order-`l` terms. -/
lemma bessel_succ_lower (l : ℕ) :
    (2*t - (l+1 : ℝ)) * bessel l t ≤ 2*t*bessel (l+1) t := by
  have h : (2*t - (l+1 : ℝ)) * bessel l t - t * bessel (l+1) t ≤ t * bessel (l+1) t := by
    apply hasSum_le _ (((bessel_sum ht l).mul_left _).sub (first_moment ht l))
      ((bessel_sum ht (l+1)).mul_left t)
    intro j
    rw [← sub_mul, show j+(l+1) = j+l+1 by omega]
    have a : (2*t - (l+1 : ℝ) - j) * term t (j+l) ≤ t * term t (j+l+1) := by
      have hp : (0 : ℝ) < ↑(j+l) + 1 := by positivity
      apply le_of_mul_le_mul_left _ hp
      rw [mul_left_comm _ t, term_succ]
      have h0 := mul_nonneg (sq_nonneg (t - (↑(j+l) + 1 : ℝ))) (term_pos ht (j+l)).le
      push_cast at h0 ⊢
      linarith
    rw [mul_left_comm, mul_left_comm t]
    exact mul_le_mul_of_nonneg_left a (term_pos ht j).le
  linarith

omit ht in
theorem bessel_ratio (l : ℕ) :
    Tendsto (fun t => bessel l t / bessel 0 t) atTop (𝓝 1) := by
  induction l with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (div_self (bessel_pos hx 0).ne').symm
  | succ l ih =>
    have h : Tendsto (fun t : ℝ => (l+1 : ℝ) / (2*t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
    have low : Tendsto (fun t => (1 - (l+1 : ℝ) / (2*t)) * (bessel l t / bessel 0 t))
        atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h).mul ih
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (bessel_pos hx 0).le
      have hx' : 0 < 2*x := by positivity
      rw [← div_self hx'.ne', ← sub_div, div_mul_eq_mul_div, div_le_iff₀ hx', mul_comm _ (2*x), div_self hx'.ne']
      exact bessel_succ_lower hx l
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact (div_le_one (bessel_pos hx 0)).mpr (bessel_le hx _)

#print axioms bessel_ratio

end KiwiLean.R552.Profile
