import KiwiLean.P5e.PriceRadial

/-! Local spherical means, independent of the Brownian price construction. -/
namespace KiwiLean.P5e.Cone.Mesh
open MeasureTheory Set Metric
noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def SphereMean (K : Set (Space d)) (f : Space d → ℝ) : Prop :=
  ∀ z : Space d, ∀ r > 0, closedBall z r ⊆ Kᶜ →
    (∫ u : sphere (0 : Space d) 1, (f (z + r • u.val) - f z)
      ∂(volume : Measure (Space d)).toSphere) = 0

end
end KiwiLean.P5e.Cone.Mesh
