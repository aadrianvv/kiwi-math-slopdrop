import KiwiLean.P4b.FBMPersistence

/-! Exact assembly of the original level-one theorem. The two
remaining prerequisites are named separately, not built into a
definition of the exponent. -/
namespace KiwiLean.P4b
open Set

universe v

theorem full_of_existence_and_benchmark
    (he : ∀ h ∈ Ioo (0:ℝ) 1, Nonempty (FBM.{0} h))
    (quarter : ∀ θ : ℝ → ℝ, StationaryRates.{0} θ → θ (1/2) = 1/4) :
    ∃ θ : ℝ → ℝ, PersistenceBounds θ ∧ θ (1/2) = 1/4 ∧ QuarterGap θ ∧
      (∀ h ∈ Ioo (0:ℝ) 1, Nonempty (FBM.{0} h)) ∧
      ∀ h ∈ Ioo (0:ℝ) 1, ∀ F : FBM.{v} h, HasLevelRate F.area F.μ (θ h) := by
  have hl (h : ℝ) (hh : h ∈ Ioo (0:ℝ) 1) : Nonempty (LampertiLaw.{0} h) := by
    obtain ⟨F⟩ := he h hh
    exact ⟨F.toLamperti hh.1⟩
  obtain ⟨θ,hθ⟩ := exists_stationary_rates hl
  have hb := stationary_bounds hθ
  have hq := quarter θ hθ
  exact ⟨θ,hb,hq,hb.signed hq,he,fun _ hh F ↦ hθ.at_fbm hh F⟩

#print axioms full_of_existence_and_benchmark

end KiwiLean.P4b
