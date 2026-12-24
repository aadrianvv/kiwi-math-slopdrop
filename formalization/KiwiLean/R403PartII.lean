import KiwiLean.R403RidgeReduction
import KiwiLean.R403RidgePropagation
import KiwiLean.R403RightLift

/-!
# R403 Part II: central symmetry of facets and the three-dimensional classification

The second boundary comparison applies to the actual spectral family
and uses the stationary realization already constructed in Part I.
The final statements use the same whole-body Lebesgue measure and
exp(2πi⟪λ,x⟫) convention as Part I.
-/

set_option autoImplicit false
open Set Module MeasureTheory TopologicalSpace
open scoped ENNReal
noncomputable section
namespace KiwiLean.R403

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {K : Set E}

open Transfer
set_option maxHeartbeats 2600000 in
theorem ridge_construction (hc : IsCompact K) (hk : Convex ℝ K) (hi : (interior K).Nonempty) :
    RidgeConstruction K := by
  intro X mX cX iX bX μ hμ sep ρ hρ γ a k B M P d hV c hs
  apply d.ridge_jumps hc hk hi hV hs
  intro f hf ι _ S hK hS _ l hl q e _ _
  refine q.compact_of_transverse d.spectral hc hK hS hf hl ?_ e
  intro α β hα hβ ha hb hspan hz _
  exact q.transverse_of_line hS d.formula.action d.projections d.moments hα hz
    (q.propagation d hS α)
    (q.right_lift d.formula.action d.projections d.moments hβ ha hb hspan)

/-- The supporting sections of full intrinsic dimension are centrally symmetric. -/
theorem HasExponentialRieszBasis.symmetric_facets (basis : HasExponentialRieszBasis K)
    (hc : IsCompact K) (hk : Convex ℝ K) (hi : (interior K).Nonempty) :
    SymmetricFacets K :=
  basis.facets_of_ridges hc hk hi (ridge_construction hc hk hi)

/-- A convex body admitting an exponential Riesz basis is a centrally
symmetric polytope with centrally symmetric facets. -/
theorem HasExponentialRieszBasis.necessity_with_facets (basis : HasExponentialRieszBasis K)
    (hc : IsCompact K) (hk : Convex ℝ K) (hi : (interior K).Nonempty) :
    (∃ V : Set E, V.Finite ∧ convexHull ℝ V = K) ∧ CentrallySymmetric K ∧ SymmetricFacets K := by
  obtain ⟨hV,hs⟩ := basis.necessity hc hk hi
  exact ⟨hV,hs,basis.symmetric_facets hc hk hi⟩

/-- In dimension three the criterion is exactly being a finite
Minkowski sum of segments. -/
theorem exponentialRieszBasis_iff_zonotope_three (hd : finrank ℝ E = 3)
    (hc : IsCompact K) (hk : Convex ℝ K) (hi : (interior K).Nonempty) :
    HasExponentialRieszBasis K ↔ IsZonotope K :=
  exponentialRieszBasis_iff_zonotope_three_of_ridges hd hc hk hi (ridge_construction hc hk hi)

#print axioms ridge_construction
#print axioms HasExponentialRieszBasis.symmetric_facets
#print axioms HasExponentialRieszBasis.necessity_with_facets
#print axioms exponentialRieszBasis_iff_zonotope_three
end KiwiLean.R403
