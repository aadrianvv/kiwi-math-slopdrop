import KiwiLean.P4b.FBMPersistenceAssembly
import KiwiLean.P4b.FBMExistence
import KiwiLean.P4b.QuarterBenchmark

/-! The original integrated-fractional-Brownian level-one persistence
theorem, including the signed quantitative gaps about the exact midpoint. -/
namespace KiwiLean.P4b
open Set

universe v

theorem full_integrated_persistence :
    ∃ θ : ℝ → ℝ, PersistenceBounds θ ∧ θ (1/2) = 1/4 ∧ QuarterGap θ ∧
      (∀ h ∈ Ioo (0:ℝ) 1, Nonempty (FBM.{0} h)) ∧
      ∀ h ∈ Ioo (0:ℝ) 1, ∀ F : FBM.{v} h, HasLevelRate F.area F.μ (θ h) := by
  apply full_of_existence_and_benchmark exists_fbm
  intro θ hθ
  obtain ⟨F⟩ := exists_fbm (1/2) (by constructor <;> norm_num)
  exact hθ.quarter F

#print axioms full_integrated_persistence

end KiwiLean.P4b
