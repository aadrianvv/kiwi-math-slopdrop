import KiwiLean.P4b.FBMLamperti
import KiwiLean.P4b.LampertiUnique
import KiwiLean.P4b.StationaryBounds

/-! Connect the stationary comparison to every continuous fractional
Brownian realization. Continuity/realization and midpoint evaluation
are deliberately separate from this transfer. -/
namespace KiwiLean.P4b
open Set Real

universe u v
noncomputable section

theorem StationaryRates.at_fbm {θ : ℝ → ℝ} (hθ : StationaryRates.{u} θ)
    {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) (F : FBM.{v} h) :
    HasLevelRate F.area F.μ (θ h) := by
  have hc : 0 < √(2+2*h) := Real.sqrt_pos.2 (by linarith [hh.1])
  have hr : 0 < 1+h := by linarith [hh.1]
  exact hθ.at_level hh (L := F.toLamperti hh.1) (F.rescales hh.1) hc hr

theorem fbm_persistence_bounds (hfbm : ∀ h ∈ Ioo (0:ℝ) 1, Nonempty (FBM.{u} h)) :
    ∃ θ : ℝ → ℝ, PersistenceBounds θ ∧
      ∀ h ∈ Ioo (0:ℝ) 1, ∀ F : FBM.{v} h, HasLevelRate F.area F.μ (θ h) := by
  have hl (h : ℝ) (hh : h ∈ Ioo (0:ℝ) 1) : Nonempty (LampertiLaw.{u} h) := by
    obtain ⟨F⟩ := hfbm h hh
    exact ⟨F.toLamperti hh.1⟩
  obtain ⟨θ,hθ⟩ := exists_stationary_rates hl
  exact ⟨θ,stationary_bounds hθ,fun _ hh F ↦ hθ.at_fbm hh F⟩

#print axioms StationaryRates.at_fbm
#print axioms fbm_persistence_bounds

end
end KiwiLean.P4b
