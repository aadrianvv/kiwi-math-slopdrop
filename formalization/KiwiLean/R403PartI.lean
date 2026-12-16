import KiwiLean.R403BodyReduction
import KiwiLean.R403PlaneAssembly
import KiwiLean.R403InvariantPackets

/-!
# R403 Part I: exponential Riesz bases on convex domains

Necessity for every finite-dimensional real inner product space, and the
planar equivalence, with the original exp(2πi⟪λ,x⟫) convention and Lebesgue
measure on the whole body. These statements do not impose boundary
regularity, prior polytopality or any spectral or dynamical hypothesis.
The facet symmetry and 3D classification from Part II are separate.
-/

open Filter MeasureTheory Set TopologicalSpace Module
open scoped ENNReal Real
noncomputable section
namespace KiwiLean.R403

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {K : Set E}

open Transfer

/-- The probability action supplies the plane data separately for each
normal, width and choice of orientation. -/
theorem plane_construction (K : Set E) : PlaneConstruction K := by
  intro X mX cX iX bX μ hμ sep ρ hρ γ a k B M P d f _ ι _ S _ ht hh
  obtain ⟨p⟩ := a.plane_phase_data d.spectral d.projections d.moments S.height S.width
  have : CompleteSpace p.F := p.complete
  obtain ⟨D⟩ := a.packet_data ((2 * π) • S.tangent) d.formula.action p.eta p.levels p.v p.v_eq
  exact ⟨p.F, p.complete, p.toTranslationPlane D (p.slab_residual ht hh)
    (fun y ω ↦ k.k ω y) d.multiplier⟩

/-- Opposite supporting sections have equal intrinsic measure. -/
theorem HasExponentialRieszBasis.balanced_sections (basis : HasExponentialRieszBasis K)
    (hc : IsCompact K) (hK : Convex ℝ K) (ho : (interior K).Nonempty) :
    BalancedSections K :=
  basis.balanced_of_planes hc hK ho (plane_construction K)

/-- Every convex body admitting an exponential Riesz basis is a
centrally symmetric polytope. -/
theorem HasExponentialRieszBasis.necessity (basis : HasExponentialRieszBasis K)
    (hc : IsCompact K) (hK : Convex ℝ K) (ho : (interior K).Nonempty) :
    (∃ V : Set E, V.Finite ∧ convexHull ℝ V = K) ∧ CentrallySymmetric K :=
  basis.necessity_of_planes hc hK ho (plane_construction K)

/-- A planar convex body admits an exponential Riesz basis exactly
when it is a centrally symmetric polygon. -/
theorem exponentialRieszBasis_iff_polygon (hd : finrank ℝ E = 2)
    (hc : IsCompact K) (hK : Convex ℝ K) (ho : (interior K).Nonempty) :
    HasExponentialRieszBasis K ↔
      (∃ V : Set E, V.Finite ∧ convexHull ℝ V = K) ∧ CentrallySymmetric K :=
  exponentialRieszBasis_iff_polygon_of_planes hd hc hK ho (plane_construction K)

#print axioms plane_construction
#print axioms HasExponentialRieszBasis.balanced_sections
#print axioms HasExponentialRieszBasis.necessity
#print axioms exponentialRieszBasis_iff_polygon

end KiwiLean.R403
