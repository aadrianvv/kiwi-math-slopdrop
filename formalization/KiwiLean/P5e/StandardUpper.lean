import KiwiLean.P5e.StandardEndpoint
import KiwiLean.P5e.PlanarGamma

/-! No external Brownian witness: specialize the strict upper bounds
to the canonical identity-covariance law constructed in P5d. -/
namespace KiwiLean.P5e
open MeasureTheory KiwiLean.P5d Pieces Metric
open scoped ENNReal NNReal
noncomputable section

theorem standard_planar_cover :
    ∃ α : ℝ, 0 ≤ α ∧ α < 1/2 ∧
      ∀ᵐ w ∂(wiener unitCov : Measure (WalkPath 2)),
        ∀ E : Set ↥unitInterval, MonotoneOn (w : WalkPath 2) E →
          ∃ C : ℝ, 0 ≤ C ∧ ∃ η : ℝ≥0, 0 < η ∧ ∀ ε : ℝ≥0, 0 < ε → ε < η →
            (coveringNumber ε (Subtype.val '' E : Set ℝ) : ℝ≥0∞) ≤
              ENNReal.ofReal (C * ((ε:ℝ)⁻¹)^α) :=
  monotone_cover (wiener_spec unitCov) standard_endpoint

theorem standard_planar_gamma_lt_half : gamma (wiener unitCov) < 1/2 :=
  planar_gamma_lt_half (wiener_spec unitCov) standard_endpoint

#print axioms standard_planar_cover
#print axioms standard_planar_gamma_lt_half
end
end KiwiLean.P5e