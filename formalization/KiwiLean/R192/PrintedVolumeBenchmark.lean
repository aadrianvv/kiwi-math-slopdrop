import KiwiLean.R192.CoordinateBallVolume
import KiwiLean.R192.AtomicClosedPolarVolume

/-! # Exact printed benchmark after specializing the determinant moment at one half -/
namespace KiwiLean.R192.PrintedVolumeBenchmark
open MeasureTheory
open R192.CoordinateBallVolume
open scoped ENNReal
noncomputable section

def eq10Coefficient (n : ℕ) (p : ℝ) : ℝ :=
  (2 * Real.pi * (p - 1) / p) ^ n /
    (Real.Gamma (1 + (n : ℝ) / p) * Real.Gamma (1 + (n : ℝ) / (p / (p - 1))))

def halfMomentConstant (n : ℕ) (α : ℝ) : ℝ :=
  (Real.sin (Real.pi * (1 / 2)) / (α * Real.sin (Real.pi * ((1 / 2) / α)))) ^ n

theorem eq10Coefficient_pos (n : ℕ) {p : ℝ} (hp : 1 < p) : 0 < eq10Coefficient n p := by
  have hp0 := zero_lt_one.trans hp
  have hq0 := div_pos hp0 (sub_pos.mpr hp)
  unfold eq10Coefficient
  have hg₁ : 0 < Real.Gamma (1 + (n : ℝ) / p) := Real.Gamma_pos_of_pos (by positivity)
  have hg₂ : 0 < Real.Gamma (1 + (n : ℝ) / (p / (p - 1))) :=
    Real.Gamma_pos_of_pos (by positivity)
  exact div_pos (pow_pos (div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (sub_pos.mpr hp)) hp0) _) (mul_pos hg₁ hg₂)

theorem exact_printed_scalar (n : ℕ) {α : ℝ} (hα : 1 / 2 < α) :
    eq10Coefficient n (2 * α) * halfMomentConstant n α = reflectionBenchmark n (2 * α) := by
  let p := 2 * α
  have ha0 : 0 < α := by linarith
  have hp0 : 0 < p := by dsimp [p]; positivity
  have ha : (1 / 2 : ℝ) / α = 1 / p := by dsimp [p]; field_simp
  have hS : 0 < Real.sin (Real.pi / p) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · apply (div_lt_iff₀ hp0).mpr
      have hh : 1 < p := by dsimp [p]; linarith
      simpa only [mul_one] using mul_lt_mul_of_pos_left hh Real.pi_pos
  unfold eq10Coefficient halfMomentConstant reflectionBenchmark
  change (2 * Real.pi * (p - 1) / p) ^ n /
      (Real.Gamma (1 + (n : ℝ) / p) * Real.Gamma (1 + (n : ℝ) / (p / (p - 1)))) *
      (Real.sin (Real.pi * (1 / 2)) / (α * Real.sin (Real.pi * ((1 / 2) / α)))) ^ n = _
  rw [ha, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two,
    show Real.pi * (1 / p) = Real.pi / p by ring]
  rw [div_mul_eq_mul_div, ← mul_pow]
  congr 2
  dsimp [p] at hS ⊢
  field_simp
  ring

theorem coordinate_comparison_of_half_moment (n : ℕ) {α : ℝ} (hα : 1 / 2 < α)
    {M : ℝ≥0∞}
    (h : ENNReal.ofReal (halfMomentConstant n α) ≤ M) :
    ENNReal.ofReal (reflectionBenchmark n (2 * α)) ≤
      ENNReal.ofReal (eq10Coefficient n (2 * α)) * M := by
  have hpos : 0 < eq10Coefficient n (2 * α) := eq10Coefficient_pos n (by linarith)
  rw [← exact_printed_scalar n hα, ENNReal.ofReal_mul hpos.le]
  gcongr

theorem coordinate_strict_of_half_moment (n : ℕ) {α : ℝ} (hα : 1 / 2 < α)
    {M : ℝ≥0∞}
    (h : ENNReal.ofReal (halfMomentConstant n α) < M) :
    ENNReal.ofReal (reflectionBenchmark n (2 * α)) <
      ENNReal.ofReal (eq10Coefficient n (2 * α)) * M := by
  have hpos : 0 < eq10Coefficient n (2 * α) := eq10Coefficient_pos n (by linarith)
  rw [← exact_printed_scalar n hα, ENNReal.ofReal_mul hpos.le]
  simpa only [mul_comm] using ENNReal.mul_lt_mul_left
    (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top h

end
end KiwiLean.R192.PrintedVolumeBenchmark
