import KiwiLean.R403RidgeJumps
import KiwiLean.R403ThreeClassification

/-! # R403 Part II reduced to the analytic ridge jump construction

The remaining assumption is quantified over stationary realizations
and actual supporting patches. The existence of the realization,
the polytope and the center, the intrinsic uniqueness theorem, the
three-dimensional geometry, and the converse basis construction are
all supplied internally. This is a conditional reduction, not a proof
of the analytic second crossing.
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

/-- A supplier for the signed ridge identities in a stationary model.
The center used on the two opposite sections is specified explicitly. -/
def RidgeConstruction (K : Set E) : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [SeparableSpace (Lp ℂ 2 μ)]
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {γ : ℝ} {a : Action E μ} {k : Kernel E X}
    {B M : E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {P : Set E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ},
    a.Realization k K ρ B M P γ →
    (∃ V : Set E, V.Finite ∧ convexHull ℝ V = K) →
    ∀ c : E, (∀ z, z ∈ K ↔ c+c-z ∈ K) → RidgeJumps a K c

theorem HasExponentialRieszBasis.facets_of_ridges (basis : HasExponentialRieszBasis K)
    (hc : IsCompact K) (hk : Convex ℝ K) (hi : (interior K).Nonempty)
    (ridges : RidgeConstruction K) : SymmetricFacets K := by
  obtain ⟨hV,c,hc'⟩ := basis.necessity hc hk hi
  obtain ⟨X, _, _, _, _, μ, _, ρ, _, a, k, B, M, P, γ, d⟩ :=
    riesz_stationary hc hk ((hasExponentialRieszBasis_iff hk).mp basis)
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact symmetricFacets_of_ridgeJumps hc hk hV hc' (ridges d hV c hc')

theorem exponentialRieszBasis_iff_zonotope_three_of_ridges (hd : finrank ℝ E = 3)
    (hc : IsCompact K) (hk : Convex ℝ K) (hi : (interior K).Nonempty)
    (ridges : RidgeConstruction K) : HasExponentialRieszBasis K ↔ IsZonotope K :=
  exponentialRieszBasis_iff_zonotope_three_of_facets hd hc hk hi
    (fun h => h.facets_of_ridges hc hk hi ridges)

end KiwiLean.R403
