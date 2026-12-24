import KiwiLean.R403ThreeGeometry
import Mathlib.Analysis.Convex.KreinMilman

/-! # Intrinsic coordinates on a supporting face

All mass comparisons on a fixed support take place in the same vector
space, the kernel of its defining linear form. The chart below is an
affine isometry translated to the chosen origin on the support. A face
of a polytope remains a polytope in these coordinates.
-/

set_option autoImplicit false

open Set Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {f : E →L[ℝ] ℝ} {p : E}

/-- Translate the section through p into its tangent vector space. -/
def tangentSection (K : Set E) (f : E →L[ℝ] ℝ) (p : E) : Set f.ker :=
  {u | p + (u:E) ∈ K}

namespace tangentSection

def chart (f : E →L[ℝ] ℝ) (p : E) : f.ker →ᵃ[ℝ] E :=
  AffineMap.const ℝ f.ker p + f.ker.subtype.toAffineMap

theorem chart_apply (f : E →L[ℝ] ℝ) (p : E) (u : f.ker) :
    chart f p u = p + (u:E) := rfl

theorem chart_injective (f : E →L[ℝ] ℝ) (p : E) : Function.Injective (chart f p) :=
  fun _ _ h => Subtype.ext (add_left_cancel h)

theorem compact (hc : IsCompact K) (f : E →L[ℝ] ℝ) (p : E) :
    IsCompact (tangentSection K f p) :=
  ((Homeomorph.addLeft p).isClosedEmbedding.comp
    f.isClosed_ker.isClosedEmbedding_subtypeVal).isCompact_preimage hc

theorem convex (hk : Convex ℝ K) (f : E →L[ℝ] ℝ) (p : E) :
    Convex ℝ (tangentSection K f p) := hk.affine_preimage (chart f p)

theorem image_eq (K : Set E) (f : E →L[ℝ] ℝ) (p : E) :
    chart f p '' tangentSection K f p = {x | x ∈ K ∧ f x = f p} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨hu, by rw [chart_apply,map_add,show f u = 0 from u.property,add_zero]⟩
  rintro x ⟨hx,h⟩
  let u : f.ker := ⟨x-p,by
    change f (x-p) = 0
    rw [map_sub,h,sub_self]⟩
  have he : chart f p u = x := add_sub_cancel p x
  exact ⟨u,show chart f p u ∈ K by rwa [he],he⟩

theorem chart_face (hp : p ∈ K) (hm : ∀ x ∈ K, f x ≤ f p) :
    chart f p '' tangentSection K f p = f.toExposed K := by
  rw [image_eq]
  exact Subset.antisymm (fun x hx => ⟨hx.1,fun y hy => (hm y hy).trans_eq hx.2.symm⟩)
    (fun x hx => ⟨hx.1,(hm x hx.1).antisymm (hx.2 p hp)⟩)

theorem finite_hull (hV : ∃ V : Set E, V.Finite ∧ convexHull ℝ V = K)
    (hp : p ∈ K) (hm : ∀ x ∈ K, f x ≤ f p) :
    ∃ W : Set f.ker, W.Finite ∧ convexHull ℝ W = tangentSection K f p := by
  obtain ⟨V,hV,rfl⟩ := hV
  let F := f.toExposed (convexHull ℝ V)
  have he := Zones.exposed (convexHull ℝ V) f
  have hc := Zones.compact_face (hV.isCompact_convexHull ℝ) f
  have hfin : (F.extremePoints ℝ).Finite :=
    hV.subset (he.isExtreme.extremePoints_subset_extremePoints.trans
      extremePoints_convexHull_subset)
  have hcl := closure_convexHull_extremePoints hc (he.convex (convex_convexHull ℝ V))
  rw [(hfin.isCompact_convexHull ℝ).isClosed.closure_eq] at hcl
  refine ⟨chart f p ⁻¹' F.extremePoints ℝ,
    hfin.preimage (chart_injective f p).injOn, ?_⟩
  apply Set.image_injective.mpr (chart_injective f p)
  rw [AffineMap.image_convexHull,chart_face hp hm]
  have hsub : F.extremePoints ℝ ⊆ range (chart f p) :=
    extremePoints_subset.trans ((chart_face hp hm).symm.subset.trans (image_subset_range _ _))
  rwa [image_preimage_eq_of_subset hsub]

theorem zero_interior (h : Patch K f p) :
    (0:f.ker) ∈ interior (tangentSection K f p) := by
  have ht : Tendsto (fun u : f.ker => (u:E)) (𝓝 0) (𝓝 0) :=
    continuous_subtype_val.tendsto _
  apply mem_interior_iff_mem_nhds.mpr
  exact (ht.eventually h).mono fun u hu => hu u.property

theorem patch_add {u : f.ker} (hu : u ∈ interior (tangentSection K f p)) :
    Patch K f (p+(u:E)) := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  filter_upwards [Metric.ball_mem_nhds (0:E) hr] with x hx hfx
  let v : f.ker := ⟨x,hfx⟩
  have h : u+v ∈ Metric.ball u r := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact show ‖x‖ < r from by simpa [Metric.mem_ball] using hx
  rw [add_assoc]
  exact hb h

theorem symmetric (h : CentrallySymmetric (tangentSection K f p)) :
    CentrallySymmetric {x | x ∈ K ∧ f x = f p} := by
  rw [← image_eq]
  obtain ⟨c,hc⟩ := h
  refine Zones.symmetric_of_reflect (c := chart f p c) ?_
  rintro _ ⟨u,hu,rfl⟩
  refine ⟨_,(hc _).mp hu,?_⟩
  change p+((c:E)+c-(u:E)) = p+c+(p+c)-(p+u)
  abel

end tangentSection
end KiwiLean.R403
