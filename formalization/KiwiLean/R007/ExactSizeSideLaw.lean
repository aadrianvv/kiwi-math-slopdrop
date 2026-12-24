import KiwiLean.R007.ConditionedSideProfile
import KiwiLean.R007.OriginalSizePrice

/-! Side law at the original integer size. The density uses the exact
Boltzmann fibre likelihood in each dequantized lattice cell. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory Filter Real KiwiLean.R007.BlockFourier
open scoped Topology

theorem exact_size_side_local (d : ℕ → ℕ) {x : ℝ}
    (loclim : Tendsto (fun n => loc (temperature n) (d n)) atTop (𝓝 x)) :
    Tendsto (fun n =>
      (sqrt (temperature n) * (sideLaw (originalTilt n)).real {d n}) *
      (pairLaw (originalTilt n) (d n)).real (sizeFiber n (d n)) /
      (boltzLaw (originalTilt n)).real (atArea n)) atTop
      (𝓝 (exp (-posteriorSlope b (clock b) * x ^ 2) / sqrt (π / posteriorSlope b (clock b)))) := by
  have hv : 0 < clock b := clock_positive (Real.log_pos (by norm_num))
  exact conditioned_side_limit b x hv
    (fun n => sqrt (temperature n) * (sideLaw (originalTilt n)).real {d n})
    (fun n => (pairLaw (originalTilt n) (d n)).real (sizeFiber n (d n)))
    (fun n => (boltzLaw (originalTilt n)).real (atArea n)) originalScale scale_pos_of_integer
    ((durfee_local_gaussian _ temperature_pos temperature_large d loclim).mul (actual_side_price d loclim))
    original_exact_size_price

def scaledJointSide (n : ℕ) (x : ℝ) : ℝ :=
  dequantized (temperature n) (temperature_pos n) x * fibreWeight n (indexedSide (temperature n) x)

theorem exact_size_side_L1 :
    Tendsto (fun n => ∫ x, |scaledJointSide n x /
      (originalScale n * (boltzLaw (originalTilt n)).real (atArea n)) -
      exp (-posteriorSlope b (clock b) * x ^ 2) / sqrt (π / posteriorSlope b (clock b))|)
      atTop (𝓝 0) := by
  have hv : 0 < clock b := clock_positive (Real.log_pos (by norm_num))
  refine conditioned_side_L1 b hv scaledJointSide
    (fun n => originalScale n * (boltzLaw (originalTilt n)).real (atArea n))
    (fun n x => mul_nonneg (dequantized_nonneg (temperature_pos n) x) (fibreWeight_nonneg n _))
    ?_ ?_ original_exact_size_price
  · intro x
    exact (dequantized_pointwise _ temperature_pos temperature_large x).mul
      (actual_side_price (fun n => indexedSide (temperature n) x)
        (indexedSide_loc _ temperature_pos temperature_large x))
  · obtain ⟨K, _, B⟩ := scaled_fibre_uniform
    have cap : ∀ᶠ n in atTop, ∀ d, fibreWeight n d ≤ K := B
    filter_upwards [cap] with n hn
    unfold scaledJointSide
    rw [dequantized_test_integral _ _ (fibreWeight_nonneg n) hn, original_side_size_mixture,
      ← tsum_mul_left]
    apply tsum_congr
    intro d
    change (sideLaw (originalTilt n)).real {d} *
      (originalScale n * (pairLaw (originalTilt n) d).real (sizeFiber n d)) =
      originalScale n * ((sideLaw (originalTilt n)).real {d} *
        (pairLaw (originalTilt n) d).real (sizeFiber n d))
    ring

#print axioms exact_size_side_local
#print axioms exact_size_side_L1
end KiwiLean.R007.SideCLT
