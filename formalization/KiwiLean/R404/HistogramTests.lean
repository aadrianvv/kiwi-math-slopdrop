import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! R404 §5: testing lattice masses against a Lipschitz function.
Replacing each atom by a constant-density mesh cell changes a test
integral by at most the mesh times the Lipschitz constant and mass.
This estimate does not depend on a probability or scaling-limit input. -/

open MeasureTheory Finset Set

namespace KiwiLean.R404

theorem histogram_cell_test {M w : ℝ} (hM : 0 < M) (hw : 0 ≤ w)
    (k : ℕ) {L : NNReal} {φ : ℝ → ℝ} (lip : LipschitzWith L φ) :
    |(∫ x in ((k : ℝ)/M)..(((k : ℝ)+1)/M), (M*w) * φ x) -
      w * φ ((k : ℝ)/M)| ≤ w * (L : ℝ) / M := by
  let a := (k : ℝ)/M
  let b := ((k : ℝ)+1)/M
  have width : b-a = M⁻¹ := by dsimp [a,b]; ring
  have width_pos : 0 < b-a := width ▸ inv_pos.mpr hM
  have hab : a ≤ b := by linarith
  have eq : (∫ x in a..b, (M*w) * φ x) - w * φ a =
      (M*w) * ∫ x in a..b, φ x - φ a := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (lip.continuous.intervalIntegrable a b) (intervalIntegrable_const), intervalIntegral.integral_const]
    rw [smul_eq_mul, width]
    field_simp
  have bound : ‖∫ x in a..b, φ x - φ a‖ ≤ ((L : ℝ) * M⁻¹) * M⁻¹ := by
    have r := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x => φ x - φ a) (a := a) (b := b) (C := (L : ℝ) * M⁻¹) ?_
    · rwa [abs_of_nonneg width_pos.le, width] at r
    intro x hx
    rw [uIoc_of_le hab] at hx
    have dist : dist x a ≤ M⁻¹ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1.le), ← width]
      linarith [hx.2]
    simpa only [Real.dist_eq, Real.norm_eq_abs] using lip.dist_le_mul_of_le dist
  change |(∫ x in a..b, (M*w) * φ x) - w * φ a| ≤ _
  rw [eq, abs_mul, abs_of_nonneg (mul_nonneg hM.le hw), ← Real.norm_eq_abs]
  calc
    _ ≤ (M*w) * (((L : ℝ) * M⁻¹) * M⁻¹) := mul_le_mul_of_nonneg_left bound (mul_nonneg hM.le hw)
    _ = _ := by field_simp

theorem histogram_window_test {M : ℝ} (hM : 0 < M) (indices : Finset ℕ)
    (mass : ℕ → ℝ) (nonneg : ∀ k ∈ indices, 0 ≤ mass k)
    {L : NNReal} {φ : ℝ → ℝ} (lip : LipschitzWith L φ) :
    |(∑ k ∈ indices, ∫ x in ((k : ℝ)/M)..(((k : ℝ)+1)/M), (M*mass k) * φ x) -
      ∑ k ∈ indices, mass k * φ ((k : ℝ)/M)| ≤
        (∑ k ∈ indices, mass k) * (L : ℝ) / M := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ k ∈ indices, mass k * (L : ℝ) / M :=
      sum_le_sum (fun k hk => histogram_cell_test hM (nonneg k hk) k lip)
    _ = _ := by simp only [div_eq_mul_inv, sum_mul]

open Filter
open scoped Topology

noncomputable def atomTest (M : ℝ) (indices : Finset ℕ) (mass : ℕ → ℝ)
    (φ : ℝ → ℝ) : ℝ := ∑ k ∈ indices, mass k * φ ((k : ℝ)/M)

noncomputable def histogramTest (M : ℝ) (indices : Finset ℕ) (mass : ℕ → ℝ)
    (φ : ℝ → ℝ) : ℝ :=
  ∑ k ∈ indices, ∫ x in ((k : ℝ)/M)..(((k : ℝ)+1)/M), (M*mass k) * φ x

theorem atom_test_limit {B limit : ℝ} (M : ℕ → ℝ) (indices : ℕ → Finset ℕ)
    (mass : ℕ → ℕ → ℝ) (hM : ∀ i, 0 < M i) (diverges : Tendsto M atTop atTop)
    (nonneg : ∀ i k, k ∈ indices i → 0 ≤ mass i k)
    (bounded : ∀ i, (∑ k ∈ indices i, mass i k) ≤ B)
    {L : NNReal} {φ : ℝ → ℝ} (lip : LipschitzWith L φ)
    (histogram : Tendsto (fun i => histogramTest (M i) (indices i) (mass i) φ)
      atTop (𝓝 limit)) :
    Tendsto (fun i => atomTest (M i) (indices i) (mass i) φ) atTop (𝓝 limit) := by
  let H (i : ℕ) := histogramTest (M i) (indices i) (mass i) φ
  let A (i : ℕ) := atomTest (M i) (indices i) (mass i) φ
  have inv : Tendsto (fun i => (M i)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp diverges
  have error : Tendsto (fun i => B * (L : ℝ) * (M i)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using inv.const_mul (B * (L : ℝ))
  have small : Tendsto (fun i => H i - A i) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) error
    rw [Real.norm_eq_abs, ← div_eq_mul_inv]
    have h := histogram_window_test (hM i) (indices i) (mass i) (nonneg i) lip
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (bounded i) L.coe_nonneg) (hM i).le)
  have lim : Tendsto H atTop (𝓝 limit) := histogram
  have eq : (fun i => H i - (H i - A i)) = A := by
    funext i
    ring
  simpa only [sub_zero, eq] using lim.sub small

#print axioms histogram_cell_test
#print axioms histogram_window_test
#print axioms atom_test_limit

end KiwiLean.R404
