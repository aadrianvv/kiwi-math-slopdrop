import Mathlib.Analysis.InnerProductSpace.Dual
import KiwiLean.R403TranslationPlane

/-! Tangential translation is precisely orthogonal projection. The residual
of an ambient translation is a real multiple of the normal character vector. -/

namespace KiwiLean.R403
open Submodule
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem normal_residual {f : E →L[ℝ] ℝ} {η : E} (h : ∀ x, inner ℝ x η = f x) (y : E) :
    ∃ c : ℝ, y - f.ker.subtypeL (f.ker.subtypeL.adjoint y) = c • η := by
  let L : Submodule ℝ E := f.ker
  have closedL : IsClosed (L : Set E) := f.isClosed_ker
  let : CompleteSpace L := closedL.completeSpace_coe
  have s : L = (ℝ ∙ η)ᗮ := by
    ext x
    rw [mem_orthogonal_singleton_iff_inner_left,h]
    exact f.mem_ker
  have hh : y - L.starProjection y ∈ Lᗮ := L.sub_starProjection_mem_orthogonal y
  have ss : Lᗮ = (ℝ ∙ η) := by rw [s, orthogonal_orthogonal]
  rw [ss] at hh
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hh
  refine ⟨c,?_⟩
  change y - L.subtypeL (L.subtypeL.adjoint y) = c • η
  rw [L.adjoint_subtypeL]
  exact hc.symm

#print axioms normal_residual
end KiwiLean.R403
