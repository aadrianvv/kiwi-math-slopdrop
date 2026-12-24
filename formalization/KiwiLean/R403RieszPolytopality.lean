import KiwiLean.R403RieszStationary
import KiwiLean.R403SupportingPlanes

/-! R403 §§1–3 from the actual exponential basis: finiteness of the hull and
pairing of its supporting facets. Equal areas are not concluded here. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace KiwiLean.R403.Transfer

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {K : Set E}

theorem polytope_of_riesz (hc : IsCompact K) (hK : Convex ℝ K) (ho : (interior K).Nonempty)
    (basis : HasExponentialBasis (volume.restrict (interior K))) :
    ∃ V : Set E, V.Finite ∧ convexHull ℝ V = K := by
  obtain ⟨X, _, _, _, _, μ, _, ρ, _, a, k, B, M, P, γ, d⟩ :=
    riesz_stationary hc hK basis
  exact polytope_of_stationary volume hK hc ho d.spectral d.atom d.continuous
    (fun z x => congrArg (fun A => A x) (d.projection z).isIdempotentElem)
    d.nonneg d.strict d.comparison

theorem paired_support_of_riesz
    (hc : IsCompact K) (hK : Convex ℝ K) (ho : (interior K).Nonempty)
    (basis : HasExponentialBasis (volume.restrict (interior K)))
    {f : E →L[ℝ] ℝ} {p : E} (hf : ∃ d, 0 < f d) (hp : p ∈ K)
    (hl : ∀ y ∈ K, f p ≤ f y) (hpatch : Patch K f p) :
    ∃ r ∈ K, f p < f r ∧ (∀ y ∈ K, f y ≤ f r) ∧ Patch K f r := by
  obtain ⟨X, _, _, _, _, μ, _, ρ, _, a, k, B, M, P, γ, d⟩ :=
    riesz_stationary hc hK basis
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact paired_support_of_stationary volume hK hc ho d.spectral d.atom d.continuous
    (fun z x => congrArg (fun A => A x) (d.projection z).isIdempotentElem)
    d.nonneg d.strict d.comparison hf hp hl hpatch

#print axioms polytope_of_riesz
#print axioms paired_support_of_riesz

end KiwiLean.R403.Transfer
