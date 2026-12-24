import KiwiLean.P5e.PolarLine

/-! The projected-orthonormal-frame definition of the spherical
Laplacian. At unit points the projection is onto the tangent plane.
For a radially constant extension its tangential Hessian trace equals
the ambient Laplacian, independently of the chosen frame. -/
namespace KiwiLean.P5e.Cone.Mesh.Polar
open Finset InnerProductSpace Laplacian
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] {f : E → ℝ} {x : E}

def tangent (x v : E) := v - inner ℝ v x • x

theorem tangent_orthogonal (hx : ‖x‖ = 1) (v : E) :
    inner ℝ (tangent x v) x = 0 := by
  rw [tangent,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hx]
  ring

def tangentTrace (b : OrthonormalBasis ι ℝ E) (f : E → ℝ) (x : E) :=
  ∑ i, second f (tangent x (b i)) x

theorem Angular.trace_eq [FiniteDimensional ℝ E] (h : Angular f)
    (b : OrthonormalBasis ι ℝ E) (hf : ContDiffAt ℝ 2 f x) :
    tangentTrace b f x = Δ f x := by
  let L := bilinearIteratedFDerivTwo ℝ f x
  have hz : L x x = 0 := h.radial_second hf
  have hh (v : E) : second f (tangent x v) x =
      second f v x - inner ℝ v x * L x v - inner ℝ v x * L v x := by
    change L (v - inner ℝ v x • x) (v - inner ℝ v x • x) =
      L v v - inner ℝ v x * L x v - inner ℝ v x * L v x
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      smul_eq_mul,hz]
    ring
  have hs (A : E →ₗ[ℝ] ℝ) : ∑ i, inner ℝ (b i) x * A (b i) = A x := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg A (b.sum_repr' x)
  have hu : ∑ i, inner ℝ (b i) x * L (b i) x = L x x := hs (L.flip x)
  simp only [tangentTrace,hh,sum_sub_distrib]
  rw [hs (L x),hu,hz,sub_zero,sub_zero,sum_second]

#print axioms Angular.trace_eq
end
end KiwiLean.P5e.Cone.Mesh.Polar
