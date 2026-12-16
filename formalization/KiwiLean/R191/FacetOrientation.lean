import KiwiLean.R191.CapMeasurability
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# R191 §4: uniqueness of an oriented facet cut

The facet's defining points together with x span the ambient affine space.
Consequently any two cutting functionals tight on these points and strictly
positive at x have proportional affine slacks with a positive scale factor.
This supplies the same exterior side when the other sample points are varied.
-/

set_option autoImplicit false

namespace KiwiLean.R191

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Signed excess over a cutting hyperplane. -/
noncomputable def cutExcess (p : CutParams E) : E →ᵃ[ℝ] ℝ :=
  p.1.toLinearMap.toAffineMap - AffineMap.const ℝ E p.2

@[simp] theorem cutExcess_apply (p : CutParams E) (z : E) :
    cutExcess p z = p.1 z - p.2 := rfl

theorem cut_proportional_of_spanning {S : Set E} {x : E} {p p' : CutParams E}
    (hspan : affineSpan ℝ (insert x S) = ⊤)
    (hp : ∀ y ∈ S, p.2 = p.1 y) (hp' : ∀ y ∈ S, p'.2 = p'.1 y) (z : E) :
    (p'.1 x - p'.2) * (p.1 z - p.2) = (p.1 x - p.2) * (p'.1 z - p'.2) := by
  have he : (p'.1 x - p'.2) • cutExcess p = (p.1 x - p.2) • cutExcess p' := by
    refine AffineMap.ext_on hspan ?_
    intro y hy
    change (p'.1 x - p'.2) * (p.1 y - p.2) = (p.1 x - p.2) * (p'.1 y - p'.2)
    rcases hy with rfl | hy
    · exact mul_comm _ _
    · rw [← hp y hy, ← hp' y hy, sub_self, sub_self, mul_zero, mul_zero]
  exact congrArg (fun f : E →ᵃ[ℝ] ℝ => f z) he

theorem strictCut_iff_of_spanning {ι : Type*} {I : Finset ι} {y : ι → E} {x : E}
    {p p' : CutParams E} (hspan : affineSpan ℝ (insert x (y '' ↑I : Set E)) = ⊤)
    (hp : ∀ i ∈ I, p.2 = p.1 (y i)) (hp' : ∀ i ∈ I, p'.2 = p'.1 (y i))
    (hpx : p.2 < p.1 x) (hpx' : p'.2 < p'.1 x) (z : E) :
    p.2 < p.1 z ↔ p'.2 < p'.1 z := by
  have he := cut_proportional_of_spanning (p := p) (p' := p') hspan
    (by rintro _ ⟨i,hi,rfl⟩; exact hp i hi)
    (by rintro _ ⟨i,hi,rfl⟩; exact hp' i hi) z
  rw [← sub_pos, ← sub_pos (a := p'.1 z), ← mul_pos_iff_of_pos_left (sub_pos.mpr hpx'), he,
    mul_pos_iff_of_pos_left (sub_pos.mpr hpx)]

end KiwiLean.R191
