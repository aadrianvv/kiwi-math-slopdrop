import KiwiLean.P4b.FBMExistence
import KiwiLean.P4b.FBMPersistence

/-! No caller-supplied process construction or rate assumption is
needed for stationary comparison on the original integrated model.
The numerical midpoint is a separate theorem. -/
namespace KiwiLean.P4b
open Set

universe v

theorem canonical_stationary_rates :
    ∃ θ : ℝ → ℝ, StationaryRates.{0} θ ∧ PersistenceBounds θ ∧
      ∀ h ∈ Ioo (0:ℝ) 1, ∀ F : FBM.{v} h, HasLevelRate F.area F.μ (θ h) := by
  obtain ⟨θ,hθ⟩ := exists_stationary_rates exists_lamperti
  exact ⟨θ,hθ,stationary_bounds hθ,fun _ hh F ↦ hθ.at_fbm hh F⟩

#print axioms canonical_stationary_rates
end KiwiLean.P4b
