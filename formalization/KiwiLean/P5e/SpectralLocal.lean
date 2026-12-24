import KiwiLean.P5e.SpectralSphere

/-! Interface between compact extraction and the global dyadic extension. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory Metric Set
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

structure BallMode (K : Set E) (r : ℝ) (H : E → ℝ) : Prop where
  ratio : 0 < r
  cont : ContinuousOn H (closedBall (0:E) 1)
  meas : Measurable H
  zero : ∀ x ∈ K, H x = 0
  pos : ∀ x ∈ closedBall (0:E) 1, x ∉ K → 0 < H x
  dyadic : ∀ x ∈ closedBall (0:E) 1, H ((2:ℝ)⁻¹ • x) = r * H x
  mean : ∀ z : E, ∀ t : ℝ, 0 < t → closedBall z t ⊆ closedBall (0:E) 1 →
    closedBall z t ⊆ Kᶜ →
      (∫ u : Surface E, H (z+t • u.val) ∂angle E) = H z

end
end KiwiLean.P5e.Cone.Caps
