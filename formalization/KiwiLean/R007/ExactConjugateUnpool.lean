import KiwiLean.R007.EvenOddConjugate

/-! No parity-conditioned conjecture is needed once adjacent true-size
masses are pooled. The Boltzmann weight of size n+1 may be arbitrary
nonnegative, even horizon dependent. The counted comparison is exactly
the true row-dominance of the conjugate shape. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionSmooth
open Switch Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal Topology

theorem unpool_bracket (g a w : ℕ → ℝ) {c : ℝ} (pos : ∀j,0<j→0<g j)
    (bounds : ∀j,0<j→a j≤w j ∧ w j≤a (j+1))
    (slow : Tendsto (fun j=>g (j+1)/g j) atTop (𝓝 1))
    (pool : Tendsto (fun j=>g j*w j) atTop (𝓝 c)) :
    Tendsto (fun j=>g j*a j) atTop (𝓝 c) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have B := pool.mul slow
  simp only [mul_one] at B
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' B (pool.comp (tendsto_add_atTop_nat 1))
  · filter_upwards [eventually_gt_atTop 0] with j hj
    change g j*w j*(g (j+1)/g j) ≤ g (j+1)*a (j+1)
    rw [show g j*w j*(g (j+1)/g j)=g (j+1)*w j by field_simp [(pos j hj).ne']]
    exact mul_le_mul_of_nonneg_left (bounds j hj).2 (pos _ (by omega)).le
  · filter_upwards with j
    exact mul_le_mul_of_nonneg_left (bounds (j+1) (by omega)).1 (pos _ (by omega)).le

/-- Literal coefficient form appropriate for fixed-temperature
Boltzmann numerators (next coefficient has multiplier q). -/
theorem conjugate_unpool (a C : ℝ) (q : ℕ → ℝ) (hq : ∀n,0 ≤ q n)
    (pool : Tendsto (fun n:ℕ => (n:ℝ)^a/total n *
      ((good n+q n*good (n+1))/(1+q n))) atTop (𝓝 C)) :
    Tendsto (fun n:ℕ => (n:ℝ)^a*(conjugateProbability n).toReal) atTop (𝓝 C) := by
  let g (n:ℕ) := (n:ℝ)^a/total n
  let w (n:ℕ) := (good n + q n*good (n+1))/(1+q n)
  have p (n:ℕ) (h:0<n):0<g n:=div_pos (Real.rpow_pos_of_pos (by exact_mod_cast h) _) (total_pos n)
  have b (n:ℕ) (h:0<n) : good n≤w n ∧ w n≤good (n+1) := by
    have H : good n ≤ good (n+1) := by unfold good;exact_mod_cast conjugate_count_step n h
    have c := hq n
    have den : 0<1+q n := by linarith
    unfold w
    constructor
    · apply (le_div_iff₀ den).mpr
      linarith only [mul_le_mul_of_nonneg_left H c]
    · apply (div_le_iff₀ den).mpr
      linarith only [H]
  have sg : Tendsto (fun n=>g (n+1)/g n) atTop (𝓝 1) := by
    have H := (power_ratio a).mul adjacent_count_ratio
    simp only [mul_one] at H
    apply H.congr';filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp [g];simp only [div_eq_mul_inv,mul_inv_rev,inv_inv];ring
  apply (unpool_bracket g good w p b sg pool).congr
  intro n
  rw [good_eq_price]
  unfold g
  ring

#print axioms conjugate_unpool
end KiwiLean.R007.PartitionSmooth

