import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Any vector is carried to its norm times a chosen coordinate vector by
an actual real orthogonal reflection. -/
namespace KiwiLean.S0006
open scoped InnerProductSpace
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem exists_align_coordinate (h : EuclideanSpace ℝ J) (j : J) :
    ∃ U : EuclideanSpace ℝ J ≃ₗᵢ[ℝ] EuclideanSpace ℝ J,
      U h = EuclideanSpace.single j ‖h‖ := by
  let w := EuclideanSpace.single j ‖h‖
  have hn : ‖h‖=‖w‖ := by simp [w,PiLp.norm_single]
  exact ⟨(ℝ ∙ (h-w))ᗮ.reflection,Submodule.reflection_sub hn⟩

#print axioms exists_align_coordinate
end KiwiLean.S0006
