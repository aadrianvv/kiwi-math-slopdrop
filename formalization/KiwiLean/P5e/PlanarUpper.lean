import KiwiLean.P5e.GraphCover
import KiwiLean.P5e.PlanarRotation

/-! Strict upper exponent for all two-coordinate monotone restrictions
of a standard planar Brownian motion. The common full-measure event
precedes the quantifier over all time sets, with no measurability or
closedness imposed on the sets. -/
namespace KiwiLean.P5e
open MeasureTheory ProbabilityTheory KiwiLean.P5d Visits Pieces Real Filter Metric
open scoped ENNReal NNReal
noncomputable section

theorem monotone_eligible {w : WalkPath 2} {E : Set ↥unitInterval} (h : MonotoneOn w E) :
    eligible rotated w (Subtype.val '' E) := by
  obtain ⟨hm,f,hf,he⟩ := rotated_short h
  exact ⟨E,f,rfl,hf,hm,he⟩

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD 2} {B : ProbabilityMeasure (WalkPath 2)}
    (H : BrownianMesh X μ B)
    (h : (B : Measure (WalkPath 2)).map (endpoint axes) = planar 1)
include H h

theorem monotone_cells :
    ∃ R : ℕ, 1 < R ∧ (∃ d : ℕ, R = 2^d) ∧ ∃ c < log (R:ℝ), ∀ᵐ w ∂(B : Measure (WalkPath 2)),
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
        ∀ E : Set ↥unitInterval, MonotoneOn (w : WalkPath 2) E →
          ((timeCells (R^n) (Subtype.val '' E)).card:ℝ) ≤ K * exp (c*n) := by
  obtain ⟨R,hR,hdy,c,hc,hw⟩ := graph_cells rotated H (rotated_law h)
  refine ⟨R,hR,hdy,c,hc,?_⟩
  filter_upwards [hw] with w he
  obtain ⟨K,hK,ht⟩ := he
  refine ⟨K,hK,?_⟩
  filter_upwards [ht] with n hn
  exact fun E hE ↦ hn _ (monotone_eligible hE)

theorem monotone_cover :
    ∃ α : ℝ, 0 ≤ α ∧ α < 1/2 ∧ ∀ᵐ w ∂(B : Measure (WalkPath 2)),
      ∀ E : Set ↥unitInterval, MonotoneOn (w : WalkPath 2) E →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ η : ℝ≥0, 0 < η ∧ ∀ ε : ℝ≥0, 0 < ε → ε < η →
        (coveringNumber ε (Subtype.val '' E : Set ℝ) : ℝ≥0∞) ≤
          ENNReal.ofReal (C * ((ε:ℝ)⁻¹)^α) := by
  obtain ⟨α,hα,hα',hw⟩ := graph_cover rotated H (rotated_law h)
  refine ⟨α,hα,hα',?_⟩
  filter_upwards [hw] with w he
  exact fun E hE ↦ he _ (monotone_eligible hE)

#print axioms monotone_cells
#print axioms monotone_cover
end
end KiwiLean.P5e