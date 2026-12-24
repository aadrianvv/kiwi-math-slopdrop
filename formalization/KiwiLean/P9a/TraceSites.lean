import KiwiLean.P9a.AxisSupport
import KiwiLean.P9a.WidthTransport

/-! Convex hulls in the normalized Euclidean coordinates and pullback of a
local group of vertices to the full lattice trace of its convex hull. -/
namespace KiwiLean.P9a.Geometry
open Set Wave2_6
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (g : RVec d ≃ₗ[ℝ] E) (o : ZVec d)

def site (z : ZVec d) := g (standardLattice (z-o))

def body (P : Poly d) := convexHull ℝ (site g o '' (P.pts : Set _))

def siteMap : RVec d ≃ᵃ[ℝ] E :=
  (AffineEquiv.vaddConst ℝ (standardLattice o)).symm.trans g.toAffineEquiv

theorem siteMap_std (z : ZVec d) :
    (siteMap g o).toAffineMap (standardLattice z) = site g o z := by
  rw [site, std_sub]
  rfl

theorem site_injective : Function.Injective (site g o) := by
  intro u v h
  have hh : u-o = v-o := standardLattice_injective (g.injective h)
  simpa only [sub_add_cancel] using congrArg (· + o) hh

theorem body_image (P : Poly d) :
    (siteMap g o).toAffineMap '' P.hull = body g o P := by
  simp only [Poly.hull, AffineMap.image_convexHull, image_image, siteMap_std, body]

theorem body_compact (P : Poly d) : IsCompact (body g o P) :=
  ((P.pts.finite_toSet.image _).isCompact_convexHull ℝ)

theorem site_support [Nontrivial E] {P : Poly d} {z : ZVec d} (hz : z ∈ P.vertices) :
    ∃ n, Supports (body g o P) (site g o z) n := by
  have he := (P.mem_vertices _).mp hz
  apply exists_support (P.pts.finite_toSet.image (site g o))
  change site g o z ∈ (body g o P).extremePoints ℝ
  rw [← body_image, ← siteMap_std, mem_extremePoints_iff_left]
  refine ⟨mem_image_of_mem _ (extremePoints_subset he), ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
  rw [← image_openSegment] at h
  have hi : Function.Injective (siteMap g o).toAffineMap := (siteMap g o).injective
  exact congrArg _ (he.2 ha hb (hi.mem_set_image.mp h))

theorem group_poly (P : Poly d) {U : Finset (ZVec d)} (hU : U ⊆ P.vertices)
    {A : Set E} (hA : Convex ℝ A) (hv : ∀ z ∈ U, site g o z ∈ A) :
    ∃ Q : Poly d, U ⊆ Q.vertices ∧ ∀ z ∈ Q.pts, site g o z ∈ A := by
  obtain ⟨Q, he⟩ := Poly.of_hull ((U.finite_toSet).image (@standardLattice d))
    (image_subset_range _ _)
  have hQ : Q.hull ⊆ P.hull := by
    rw [he]
    exact convexHull_mono (image_mono (Finset.coe_subset.mpr (hU.trans P.vertices_sub)))
  refine ⟨Q, ?_, ?_⟩
  · intro z hz
    have hz' : standardLattice z ∈ Q.hull := by
      rw [he]
      exact subset_convexHull ℝ _ ⟨z, hz, rfl⟩
    exact (Q.mem_vertices _).mpr (inter_extremePoints_subset_extremePoints_of_subset hQ
      ⟨hz', (P.mem_vertices _).mp (hU hz)⟩)
  have hs : (siteMap g o).toAffineMap '' Q.hull ⊆ A := by
    rw [he, AffineMap.image_convexHull]
    apply convexHull_min _ hA
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [siteMap_std]
    exact hv z hz
  intro z hz
  rw [← siteMap_std]
  exact hs (mem_image_of_mem _ ((Q.mem_hull _).mpr hz))

#print axioms site_support
#print axioms group_poly
end
end KiwiLean.P9a.Geometry
