import KiwiLean.R404.AffineHistogramTests
import KiwiLean.R404.DensityUniqueness

/-! R404 §5: control the total Riemann-cell replacement error at
order zero. A bounded local mesh length makes the affine correction
vanish along with the atom-to-histogram error. -/

open Filter MeasureTheory Set Finset
open scoped Topology

namespace KiwiLean.R404

noncomputable def affineTest (M C : ℝ) (indices : Finset ℕ) (q : ℕ → ℝ)
    (φ : ℝ → ℝ) : ℝ :=
  ∑ k ∈ indices, ∫ x in ((k : ℝ)/M)..(((k+1 : ℕ) : ℝ)/M), gridCell M C 0 q k x * φ x

theorem affine_window_test {M C B L : ℝ} (hM : 0 < M) (I : Finset ℕ)
    (q : ℕ → ℝ) {φ : ℝ → ℝ} (cφ : Continuous φ)
    (bound : ∀ k ∈ I, |scaled M C 1 q k| ≤ B)
    (φbound : ∀ x, |φ x| ≤ L) :
    |affineTest M C I q φ - histogramTest M I (fun k => C*q k) φ| ≤
      (I.card : ℝ) * (B * L / M^2) := by
  unfold affineTest histogramTest
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _k ∈ I, B * L / M^2 := by
      apply sum_le_sum
      intro k hk
      have h := affine_cell_test hM 0 k q cφ (bound k hk) (fun x _ => φbound x)
      simpa [Nat.cast_succ, scaled, diff, mul_left_comm, mul_assoc] using h
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem affine_tent_limit_of_atoms {B L massBound c r target : ℝ}
    (hB : 0 ≤ B) (hr : 0 < r)
    (M C : ℕ → ℝ) (I : ℕ → Finset ℕ) (q : ℕ → ℕ → ℝ)
    (hM : ∀ n, 0 < M n) (diverges : Tendsto M atTop atTop)
    (width : ∀ n, ((I n).card : ℝ) ≤ L * M n)
    (slope : ∀ n k, k ∈ I n → |scaled (M n) (C n) 1 (q n) k| ≤ B)
    (nonneg : ∀ n k, k ∈ I n → 0 ≤ C n * q n k)
    (mass : ∀ n, (∑ k ∈ I n, C n * q n k) ≤ massBound)
    (atoms : Tendsto (fun n => atomTest (M n) (I n) (fun k => C n*q n k) (tent c r))
      atTop (𝓝 target)) :
    Tendsto (fun n => affineTest (M n) (C n) (I n) (q n) (tent c r))
      atTop (𝓝 target) := by
  let A (n : ℕ) := atomTest (M n) (I n) (fun k => C n*q n k) (tent c r)
  let H (n : ℕ) := histogramTest (M n) (I n) (fun k => C n*q n k) (tent c r)
  let F (n : ℕ) := affineTest (M n) (C n) (I n) (q n) (tent c r)
  let K := L * B * r + massBound
  have inv : Tendsto (fun n => (M n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp diverges
  have err : Tendsto (fun n => K * (M n)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using inv.const_mul K
  have small : Tendsto (fun n => F n - A n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) err
    rw [Real.norm_eq_abs]
    have e : F n - A n = (F n - H n) + (H n - A n) := by ring
    rw [e]
    have h1 : |F n - H n| ≤ ((I n).card : ℝ) * (B * r / M n^2) :=
      affine_window_test (hM n) (I n) (q n) (tent_lipschitz c r).continuous
        (slope n) (fun x => by
          rw [abs_of_nonneg (le_max_left ..)]
          exact max_le hr.le (sub_le_self _ dist_nonneg))
    have h2 : |H n - A n| ≤ massBound / M n := by
      have h := histogram_window_test (hM n) (I n) (fun k => C n*q n k)
        (nonneg n) (tent_lipschitz c r)
      simp only [NNReal.coe_one, mul_one] at h
      exact h.trans (div_le_div_of_nonneg_right (mass n) (hM n).le)
    have h3 : ((I n).card : ℝ) * (B*r/M n^2) ≤ (L*B*r) / M n := by
      calc
        _ ≤ (L * M n) * (B*r/M n^2) := mul_le_mul_of_nonneg_right (width n) (by positivity)
        _ = _ := by field_simp
    calc
      _ ≤ |F n - H n| + |H n - A n| := abs_add_le ..
      _ ≤ (L*B*r) / M n + massBound / M n := add_le_add (h1.trans h3) h2
      _ = _ := by dsimp [K]; rw [add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]
  have ident : (fun n => A n + (F n - A n)) = F := by funext n; ring
  have a : Tendsto A atTop (𝓝 target) := atoms
  simpa only [ident, add_zero] using a.add small

#print axioms affine_window_test
#print axioms affine_tent_limit_of_atoms

end KiwiLean.R404
