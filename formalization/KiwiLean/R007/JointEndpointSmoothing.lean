import Mathlib.MeasureTheory.Function.L2Space
/-! Pairing an arbitrary joint two-end test through the Hilbert-space-valued
row form. No factorization of the test as a product of the two ends is used.
The bound is the one-unit smoothing step upgrading a spectral operator-norm
estimate to uniformity over joint raw cap events. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open MeasureTheory
open scoped RealInnerProductSpace
variable {X V : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem joint_row_spectral_bound (K W : Lp V 2 μ) (A : V →L[ℝ] V) :
    |∫ x, ⟪K x,A (W x)⟫ ∂μ| ≤ ‖K‖ * (‖A‖ * ‖W‖) := by
  have E : (∫ x, ⟪K x,A (W x)⟫ ∂μ) = ⟪K,A.compLp W⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [A.coeFn_compLp W] with x hx
    rw [hx]
  rw [E]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (A.norm_compLp_le W) (norm_nonneg _))

/-- The factor 1/p, rather than 1/p², survives the two actual pin
normalizations when the single joint test has row L² norm at most p. -/
theorem joint_row_pin_error (K W : Lp V 2 μ) (A : V →L[ℝ] V) {p δ : ℝ}
    (hp : 0 < p) (e : ‖A‖ ≤ δ) (hw : ‖W‖ ≤ p) :
    |(∫ x, ⟪K x,A (W x)⟫ ∂μ)/p^2| ≤ ‖K‖ * δ /p := by
  rw [abs_div,abs_of_pos (pow_pos hp _)]
  calc
    _ ≤ (‖K‖*(δ*p))/p^2 :=
      div_le_div_of_nonneg_right ((joint_row_spectral_bound K W A).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul e hw (norm_nonneg _) ((norm_nonneg _).trans e)) (norm_nonneg _))) (sq_nonneg _)
    _ = _ := by field_simp;ring

#print axioms joint_row_spectral_bound
#print axioms joint_row_pin_error
end KiwiLean.R007.Gaussian
