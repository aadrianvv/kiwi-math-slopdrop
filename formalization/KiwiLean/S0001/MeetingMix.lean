import KiwiLean.S0001.MeetingFinite
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators

namespace KiwiLean.S0001

variable {ι : Type*} [Fintype ι]

/-- Weighted finite-state density variance controls total variation. -/
theorem density_tv_sq_le (p f : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) :
    4 * (totalVariation (fun i => p i * f i) p)^2 ≤ ∑ i, p i * (f i-1)^2 := by
  have hcs : (∑ i, p i * |f i-1|)^2 ≤ (∑ i, p i) * (∑ i, p i * (f i-1)^2) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    · exact fun i _ => hp i
    · exact fun i _ => mul_nonneg (hp i) (sq_nonneg _)
    · intro i hi
      rw [mul_pow, sq_abs]
      ring_nf
      exact le_rfl
  rw [hs, one_mul] at hcs
  unfold totalVariation
  have he : ∀ i, |p i * f i - p i| = p i * |f i-1| := fun i => by
    have heq : p i * f i - p i = p i * (f i-1) := by ring
    rw [heq, abs_mul, abs_of_nonneg (hp i)]
  simp_rw [he]
  nlinarith

/-- The simple numerical comparison producing TV < 1/8 at time 4H. -/
theorem density_tv_lt_one_eighth (p f : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (hvar : ∑ i, p i * (f i-1)^2 ≤ 3 * Real.exp (-6)) :
    totalVariation (fun i => p i*f i) p < 1/8 := by
  have hcs := (density_tv_sq_le p f hp hs).trans hvar
  have hpow : 64 < Real.exp 6 := by
    have h := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num : (0:ℝ) ≤ 2) (by decide : 6 ≠ 0)
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact h
  have hex : 3 * Real.exp (-6) < 1/16 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_lt_iff₀ (Real.exp_pos _)).2
    linarith
  by_contra hn
  have hn := le_of_not_gt hn
  have h := (hcs.trans_lt hex)
  nlinarith [mul_nonneg (show 0 ≤ totalVariation (fun i => p i*f i) p - 1/8 by linarith)
    (show 0 ≤ totalVariation (fun i => p i*f i) p + 1/8 by linarith)]

end KiwiLean.S0001
