module

public import KiwiLean.Wave14_4CrossBoundary
public import KiwiLean.Wave14_4Geometry

/-! Interpret exact convex-hull boundary realizations as strict supporting data. -/
@[expose] public section
namespace KiwiLean.Wave14_4

open Set

/-- In an exact convex-hull boundary realization, every listed facet admits a supporting
affine function that vanishes on its vertices and is strictly positive at all other vertices. -/
theorem ConvexBoundaryRealization.affineFacetRealization {r : ℕ} {F : FacetFamily}
    (h : ConvexBoundaryRealization r F) : AffineFacetRealization r F := by
  obtain ⟨x, hinj, _, hvertices, hfacets, _⟩ := h
  let V := (vertexLabels F : Set ℤ)
  let P := convexHull ℝ (x '' V)
  refine ⟨x, fun f hf => ?_⟩
  obtain ⟨_, hind, he, _⟩ := hfacets f hf
  refine ⟨hind, ?_⟩
  by_cases hne : f.Nonempty
  · let Q := convexHull ℝ (x '' (f : Set ℤ))
    have hvP {v : ℤ} (hv : v ∈ V) : x v ∈ P :=
      subset_convexHull ℝ _ ⟨v, hv, rfl⟩
    have hvQ {v : ℤ} (hv : v ∈ f) : x v ∈ Q :=
      subset_convexHull ℝ _ ⟨v, hv, rfl⟩
    have hfV {v : ℤ} (hv : v ∈ f) : v ∈ V :=
      Finset.mem_biUnion.mpr ⟨f, hf, hv⟩
    have mem_q {v : ℤ} (hv : v ∈ V) : x v ∈ Q ↔ v ∈ f := by
      refine ⟨fun hvQ' => ?_, hvQ⟩
      have hvPext : x v ∈ P.extremePoints ℝ := by
        change x v ∈ (convexHull ℝ (x '' V)).extremePoints ℝ
        rw [hvertices]
        exact ⟨v, hv, rfl⟩
      have hvQext : x v ∈ Q.extremePoints ℝ :=
        inter_extremePoints_subset_extremePoints_of_subset he.subset ⟨hvQ', hvPext⟩
      obtain ⟨w, hw, hwv⟩ := extremePoints_convexHull_subset hvQext
      exact hinj (hfV hw) hv hwv ▸ hw
    obtain ⟨u, hu⟩ := hne
    obtain ⟨l, hl⟩ := he ⟨x u, hvQ hu⟩
    change Q = {y ∈ P | ∀ z ∈ P, l z ≤ l y} at hl
    have hub : x u ∈ {y ∈ P | ∀ z ∈ P, l z ≤ l y} := hl ▸ hvQ hu
    refine ⟨-l.toLinearMap, l (x u), ?_, ?_⟩
    · intro v hv
      have hvb : x v ∈ {y ∈ P | ∀ z ∈ P, l z ≤ l y} := hl ▸ hvQ hv
      have hEq := le_antisymm (hub.2 _ hvb.1) (hvb.2 _ hub.1)
      change -l (x v) + l (x u) = 0
      rw [hEq, neg_add_cancel]
    · intro v hv hnot
      have hlt : l (x v) < l (x u) := by
        apply lt_of_not_ge
        intro hvu
        have hvb : x v ∈ {y ∈ P | ∀ z ∈ P, l z ≤ l y} :=
          ⟨hvP hv, fun z hz => (hub.2 z hz).trans hvu⟩
        apply hnot ((mem_q hv).mp ?_)
        rwa [hl]
      change 0 < -l (x v) + l (x u)
      simpa only [sub_eq_add_neg, add_comm] using sub_pos.mpr hlt
  · have hf0 : f = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    refine ⟨0, 1, ?_, ?_⟩
    · simp [hf0]
    · simp

#print axioms ConvexBoundaryRealization.affineFacetRealization

end KiwiLean.Wave14_4
