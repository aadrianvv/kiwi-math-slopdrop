import KiwiLean.R007.ExactShiftedShellPolynomial
import KiwiLean.R007.ExactWeightedQuarterLaw

/-! A polynomial lower-slope allowance is enough to sum the entire
damped law. Half of the exponential pays for large negative slopes. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT
open scoped ENNReal NNReal Topology

def dampingBill (A : ℝ≥0∞) (k : ℕ) :=
  ENNReal.ofReal (exp (1/64)) * A * expShellConstant k (1/64)

theorem slope_bill_finite {A : ℝ≥0∞} (af : A ≠ ∞) (k : ℕ) : dampingBill A k ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top af)
    (exp_shell_finite _ (by norm_num))

theorem damped_mass {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (t : Ω → ℝ)
    (A : ℝ≥0∞) (k : ℕ)
    (cap : ∀ j : ℕ, μ {x | -(j:ℝ) ≤ t x} ≤ A * ENNReal.ofReal ((1+(j:ℝ))^k)) :
    (∫⁻ x, ENNReal.ofReal (exp (min 0 (t x)/64)) ∂μ) ≤ dampingBill A k := by
  let stage := fun x => ⌈-t x⌉₊
  let fee := ENNReal.ofReal (exp (1/64))
  have envelope (x : Ω) : ENNReal.ofReal (exp (min 0 (t x)/64)) ≤
      fee * ENNReal.ofReal (exp (-(1/64)*(stage x:ℝ))) := by
    unfold fee
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp]
    by_cases h : 0 ≤ t x
    · simp [stage,Nat.ceil_eq_zero.mpr (neg_nonpos.mpr h),min_eq_left h]
    · have h' := Nat.ceil_lt_add_one (neg_nonneg.mpr (le_of_not_ge h))
      unfold stage
      linarith only [h',min_le_right (0:ℝ) (t x)]
  have count (j : ℕ) : μ {x | stage x ≤ j} ≤ A * ENNReal.ofReal ((1+0+(j:ℝ))^k) := by
    rw [add_zero]
    exact (measure_mono (fun _ hx => neg_le.mp (Nat.ceil_le.mp hx))).trans (cap j)
  simpa only [fee,dampingBill,add_zero,one_pow,ENNReal.ofReal_one,mul_one] using
    shifted_shell_polynomial μ stage _ A fee k (le_refl 0) envelope count

theorem damped_mass_on {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (t : Ω → ℝ)
    (A : ℝ≥0∞) (k : ℕ)
    (cap : ∀ j : ℕ, μ {x | -(j:ℝ) ≤ t x} ≤ A * ENNReal.ofReal ((1+(j:ℝ))^k))
    (S : Set Ω) (ms : MeasurableSet S) (R : ℝ) (low : ∀ x ∈ S, min 0 (t x) ≤ -R) :
    (∫⁻ x in S, ENNReal.ofReal (slopeDamping (t x)) ∂μ) ≤
      ENNReal.ofReal (exp (-R/64)) * dampingBill A k := by
  let g := fun x => ENNReal.ofReal (exp (min 0 (t x)/64))
  have small : ∀ x ∈ S, ENNReal.ofReal (slopeDamping (t x)) ≤ ENNReal.ofReal (exp (-R/64)) * g x := by
    intro x hx
    unfold g slopeDamping
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp]
    linarith only [low x hx]
  apply (setLIntegral_mono' ms small).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (setLIntegral_le_lintegral _ _ |>.trans (damped_mass μ t A k cap)) _

#print axioms damped_mass_on
end KiwiLean.R007.BlockFourier.MacroBridge
