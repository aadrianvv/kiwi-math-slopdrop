import KiwiLean.R403ThreeGeometry
import KiwiLean.R403ZonotopeBasis
import KiwiLean.R403PartI

/-! # Reduction of the 3D classification to facet necessity

The finite-hull and whole-body symmetry inputs are proved in Part I.
The only additional hypothesis of the reduction below is symmetry of
actual supporting facets, not a condition on every support and not an
assumption about the existence of a zonotope representation.
-/

set_option autoImplicit false

open Set Module
noncomputable section
namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E}

/-- Necessity, given the supporting-facet symmetry conclusion of Part II. -/
theorem HasExponentialRieszBasis.zonotope_of_symmetric_facets_three
    (basis : HasExponentialRieszBasis K) (hd : finrank ℝ E = 3)
    (hc : IsCompact K) (hk : Convex ℝ K) (hi : (interior K).Nonempty)
    (hF : SymmetricFacets K) : IsZonotope K := by
  obtain ⟨hV,hs⟩ := basis.necessity hc hk hi
  exact (zonotope_iff_symmetric_facets_three hd hV (hi.mono interior_subset)).mpr ⟨hs,hF⟩

/-- The remaining implication for the 3D result is exactly facet symmetry. -/
theorem exponentialRieszBasis_iff_zonotope_three_of_facets (hd : finrank ℝ E = 3)
    (hc : IsCompact K) (hk : Convex ℝ K) (hi : (interior K).Nonempty)
    (hF : HasExponentialRieszBasis K → SymmetricFacets K) :
    HasExponentialRieszBasis K ↔ IsZonotope K :=
  ⟨fun h => h.zonotope_of_symmetric_facets_three hd hc hk hi (hF h),
    exponentialRieszBasis_of_zonotope_three hd hi⟩

end KiwiLean.R403
