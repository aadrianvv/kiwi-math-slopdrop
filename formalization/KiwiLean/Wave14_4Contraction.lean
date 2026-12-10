module

public import KiwiLean.Wave14_4Support
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! Supporting facet configurations descend to links by quotienting out the face columns. -/

@[expose] public section
namespace KiwiLean.Wave14_4

open Finset

private theorem subset_independent {r : ℕ} {p : ℤ → Fin r → ℝ} {f g : Facet}
    (hfg : f ⊆ g) (hi : LinearIndependent ℝ (fun v : g => p v)) :
    LinearIndependent ℝ (fun v : f => p v) :=
  hi.comp (fun v : f => (⟨v.val, hfg v.property⟩ : g)) (fun _ _ he =>
    Subtype.ext (congrArg (fun w : g => (w : ℤ)) he))

private theorem range_subset_eq_image {r : ℕ} (p : ℤ → Fin r → ℝ) {f g : Facet}
    (hfg : f ⊆ g) :
    Set.range (fun v : f => p v) = (fun v : g => p v) '' {v : g | (v : ℤ) ∈ f} := by
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨⟨v.val, hfg v.property⟩, v.property, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v.val, hv⟩, rfl⟩

/-- A supported realization contracts to a supported realization of the link of any face. -/
theorem supportingFacets_link {r : ℕ} {F : FacetFamily} {s : Facet}
    (h : HasSupportingFacets (r+s.card) F) (hs : IsFace F s) :
    HasSupportingFacets r (facetLink s F) := by
  classical
  obtain ⟨p, hp⟩ := h
  let E := Fin (r+s.card) → ℝ
  let U : Submodule ℝ E := Submodule.span ℝ (Set.range (fun v : s => p v))
  obtain ⟨f₀, hf₀, hs₀⟩ := hs
  have hU : Module.finrank ℝ U = s.card := by
    have hi := subset_independent hs₀ (hp f₀ hf₀).independent
    simpa [U] using finrank_span_eq_card hi
  have hq : Module.finrank ℝ (E ⧸ U) = Module.finrank ℝ (Fin r → ℝ) := by
    have he := U.finrank_quotient_add_finrank
    simp only [hU, E, Module.finrank_fin_fun] at he ⊢
    omega
  let e : (E ⧸ U) ≃ₗ[ℝ] (Fin r → ℝ) := LinearEquiv.ofFinrankEq _ _ hq
  refine ⟨fun v => e (U.mkQ (p v)), ?_⟩
  intro f hf
  obtain ⟨g, hg, hsg, rfl⟩ := mem_facetLink.mp hf
  have hsupp := hp g hg
  have hfg : g \ s ⊆ g := sdiff_subset
  constructor
  · have hi := subset_independent hfg hsupp.independent
    have hi' : LinearIndependent ℝ (fun v : (g \ s : Facet) => U.mkQ (p v)) := by
      apply hi.map
      rw [Submodule.ker_mkQ]
      change Disjoint (Submodule.span ℝ (Set.range (fun v : (g \ s : Facet) => p v)))
        (Submodule.span ℝ (Set.range (fun v : s => p v)))
      rw [range_subset_eq_image p hfg, range_subset_eq_image p hsg]
      apply hsupp.independent.disjoint_span_image
      refine Set.disjoint_left.mpr ?_
      intro z hz hzs
      exact (mem_sdiff.mp hz).2 hzs
    exact hi'.map' e.toLinearMap e.ker
  · obtain ⟨L, hzero, hpos⟩ := hsupp.support
    have hUL : U ≤ LinearMap.ker L := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨v, rfl⟩
      exact LinearMap.mem_ker.mpr (hzero v (hsg v.property))
    let L' := (U.liftQ L hUL).comp e.symm.toLinearMap
    have hLe (v : ℤ) : L' (e (U.mkQ (p v))) = L (p v) := by
      simp [L']
    refine ⟨L', fun v hv => (hLe v).trans (hzero v (hfg hv)), ?_⟩
    intro v hv hnot
    rw [hLe]
    obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp hv
    obtain ⟨a, ha, _, rfl⟩ := mem_facetLink.mp ht
    obtain ⟨hva, hnvs⟩ := mem_sdiff.mp hvt
    apply hpos v (mem_biUnion.mpr ⟨a, ha, hva⟩)
    exact fun hvg => hnot (mem_sdiff.mpr ⟨hvg, hnvs⟩)

#print axioms supportingFacets_link

end KiwiLean.Wave14_4
