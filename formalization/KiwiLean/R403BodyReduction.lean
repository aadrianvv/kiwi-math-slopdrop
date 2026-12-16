import KiwiLean.R403Conventions
import KiwiLean.R403FlexiblePlanes
import KiwiLean.R403Symmetry
import KiwiLean.R403PlanarSufficiency

/-!
# R403 Part I: reduction of the body theorem to the invariant packet construction

The single additional input is a construction of the tangential packet
operators for a stationary realization, separately in each orientation.
This file uses the original closed-body and 2π frequency conventions.
-/

open Filter MeasureTheory Set TopologicalSpace Module
open scoped ENNReal
noncomputable section
namespace KiwiLean.R403

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {K : Set E}

open Transfer

/-- The packet construction is quantified over probability-space models,
not over bases or geometric conclusions. Width and orientation may vary. -/
def PlaneConstruction (K : Set E) : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [SeparableSpace (Lp ℂ 2 μ)]
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {γ : ℝ} {a : Action E μ} {k : Kernel E X}
    {B M : E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {P : Set E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}, a.Realization k K ρ B M P γ →
    ∀ (f : E →L[ℝ] ℝ), f ≠ 0 → ∀ {ι : Type u} [Finite ι] (S : Slab E f.ker ι),
    S.ClosedDescription K → S.tangent = f.ker.subtypeL → (S.height = f ∨ S.height = -f) →
    ∃ (F : Submodule ℂ (Lp ℂ 2 μ)) (_ : CompleteSpace F),
      Nonempty (S.TranslationPlane P B a.koopman F)

/-- Area balance follows from the basis and the tangential packet lemma. -/
theorem HasExponentialRieszBasis.balanced_of_planes (basis : HasExponentialRieszBasis K)
    (hc : IsCompact K) (hK : Convex ℝ K) (ho : (interior K).Nonempty)
    (planes : PlaneConstruction K) : BalancedSections K := by
  obtain ⟨X, _, _, _, _, μ, _, ρ, _, a, k, B, M, P, γ, d⟩ :=
    riesz_stationary hc hK ((hasExponentialRieszBasis_iff hK).mp basis)
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact d.balanced_sections hc hK ho (planes d)

/-- Necessity in every dimension, with the packet lemma explicit. -/
theorem HasExponentialRieszBasis.necessity_of_planes (basis : HasExponentialRieszBasis K)
    (hc : IsCompact K) (hK : Convex ℝ K) (ho : (interior K).Nonempty)
    (planes : PlaneConstruction K) :
    (∃ V : Set E, V.Finite ∧ convexHull ℝ V = K) ∧ CentrallySymmetric K := by
  have hp := basis.polytope hc hK ho
  exact ⟨hp, centrallySymmetric_of_balancedSections hc hK ho hp
    (basis.balanced_of_planes hc hK ho planes)⟩

/-- Planar sufficiency in the exact original conventions. -/
theorem exponentialRieszBasis_of_polygon (hd : finrank ℝ E = 2)
    (hV : ∃ V : Set E, V.Finite ∧ convexHull ℝ V = K)
    (ho : (interior K).Nonempty) (hs : CentrallySymmetric K) :
    HasExponentialRieszBasis K :=
  hasExponentialRieszBasis_iff_angular.mpr
    (exponentialBasis_of_centrallySymmetric_polygon volume hd hV ho hs)

/-- Both directions in dimension two, with the packet lemma explicit. -/
theorem exponentialRieszBasis_iff_polygon_of_planes (hd : finrank ℝ E = 2)
    (hc : IsCompact K) (hK : Convex ℝ K) (ho : (interior K).Nonempty)
    (planes : PlaneConstruction K) :
    HasExponentialRieszBasis K ↔
      (∃ V : Set E, V.Finite ∧ convexHull ℝ V = K) ∧ CentrallySymmetric K :=
  ⟨fun h ↦ h.necessity_of_planes hc hK ho planes,
    fun h ↦ exponentialRieszBasis_of_polygon hd h.1 ho h.2⟩

#print axioms HasExponentialRieszBasis.balanced_of_planes
#print axioms HasExponentialRieszBasis.necessity_of_planes
#print axioms exponentialRieszBasis_of_polygon
#print axioms exponentialRieszBasis_iff_polygon_of_planes

end KiwiLean.R403
