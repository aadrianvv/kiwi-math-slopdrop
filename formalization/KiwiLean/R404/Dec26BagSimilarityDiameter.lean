import KiwiLean.R404.Dec25CorridorSimilarityBag
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.MetricSpace.IsometricSMul

/-! Exact transport of the physical cutoff, for any set (empty included).
A similarity is used here, not an angle-preserving nonlinear map: the
cutoff is Cartesian max distance, the norm on the product space. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open Set Metric
open scoped Pointwise
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem diam_dil_image (c:E){s:ℝ}(sp:0<s)(K:Set E):
    diam (dil c s '' K)=s*diam K:=by
  let a:E:=c-s•c
  have eq:dil c s '' K=(fun x:E=>a+x) '' (s • K):=by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨s•x,⟨x,hx,rfl⟩,?_⟩
      simp only [a,dil,smul_sub]
      abel
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      refine ⟨x,hx,?_⟩
      simp only [a,dil,smul_sub]
      abel
  rw [eq,(isometry_add_left a).diam_image,diam_smul₀,Real.norm_eq_abs,abs_of_pos sp]

#print axioms diam_dil_image
end KiwiLean.R404.GPSRoom
end
