module

public import KiwiLean.Wave14_4Links

/-! Boundary ridge membership and its compatibility with links and relabellings. -/
@[expose] public section
namespace KiwiLean.Wave14_4

open Finset

private theorem erase_coface_iff {r f : Facet} {v : ℤ} :
    v ∈ f ∧ f.erase v = r ↔ v ∉ r ∧ insert v r = f := by
  constructor
  · rintro ⟨hv, rfl⟩
    exact ⟨notMem_erase _ _, insert_erase hv⟩
  · rintro ⟨hv, rfl⟩
    exact ⟨mem_insert_self _ _, erase_insert hv⟩

/-- A boundary ridge has exactly one vertex that extends it to a member of the family. -/
theorem mem_boundaryRidges_iff {r : Facet} {F : FacetFamily} :
    r ∈ boundaryRidges F ↔ ∃! v, v ∉ r ∧ insert v r ∈ F := by
  simp only [boundaryRidges, mem_filter, mem_biUnion, mem_image, card_eq_one_iff_existsUnique]
  constructor
  · rintro ⟨_, f, hf, huniq⟩
    obtain ⟨v, hv, he⟩ := hf.2
    obtain ⟨hvr, hfr⟩ := erase_coface_iff.mp ⟨hv, he⟩
    refine ⟨v, ⟨hvr, hfr ▸ hf.1⟩, ?_⟩
    intro w hw
    have hwf := huniq (insert w r) ⟨hw.2, w, mem_insert_self _ _, erase_insert hw.1⟩
    have hw' : w ∈ insert v r := by
      rw [hfr, ← hwf]
      exact mem_insert_self _ _
    exact (mem_insert.mp hw').resolve_right hw.1
  · rintro ⟨v, hv, huniq⟩
    refine ⟨⟨insert v r, hv.2, v, mem_insert_self _ _, erase_insert hv.1⟩,
      insert v r, ⟨hv.2, v, mem_insert_self _ _, erase_insert hv.1⟩, ?_⟩
    rintro f ⟨hf, w, hw, he⟩
    obtain ⟨hwr, hfr⟩ := erase_coface_iff.mp ⟨hw, he⟩
    have hwv := huniq w ⟨hwr, hfr ▸ hf⟩
    rw [← hwv, hfr]

/-- Recover the extending facet from a member of a link. -/
theorem mem_facetLink_iff_disjoint_union {A r : Facet} {F : FacetFamily} :
    r ∈ facetLink A F ↔ Disjoint r A ∧ r ∪ A ∈ F := by
  rw [mem_facetLink]
  constructor
  · rintro ⟨f, hf, hAf, rfl⟩
    refine ⟨disjoint_sdiff.symm, ?_⟩
    rw [sdiff_union_of_subset hAf]
    exact hf
  · rintro ⟨h, hr⟩
    refine ⟨r ∪ A, hr, subset_union_right, ?_⟩
    ext v
    simp only [mem_sdiff, mem_union]
    exact ⟨fun hv => hv.1.resolve_right hv.2, fun hv => ⟨Or.inl hv, disjoint_left.mp h hv⟩⟩

/-- Taking a link commutes with keeping ridges incident to exactly one facet. -/
theorem facetLink_boundary (A : Facet) (F : FacetFamily) :
    facetLink A (boundaryRidges F) = boundaryRidges (facetLink A F) := by
  ext r
  simp only [mem_facetLink_iff_disjoint_union, mem_boundaryRidges_iff]
  have transfer (hrA : Disjoint r A) (v : ℤ) :
      (v ∉ r ∪ A ∧ insert v (r ∪ A) ∈ F) ↔
        (v ∉ r ∧ Disjoint (insert v r) A ∧ insert v r ∪ A ∈ F) := by
    rw [insert_union, disjoint_insert_left]
    simp [mem_union, hrA, and_assoc]
  constructor
  · rintro ⟨hrA, v, hv, hu⟩
    exact ⟨v, (transfer hrA v).mp hv, fun w hw => hu w ((transfer hrA w).mpr hw)⟩
  · rintro ⟨v, hv, hu⟩
    have hrA : Disjoint r A := hv.2.1.mono_left (subset_insert _ _)
    exact ⟨hrA, v, (transfer hrA v).mpr hv, fun w hw => hu w ((transfer hrA w).mp hw)⟩

private theorem coface_map {e : ℤ ↪ ℤ} {F : FacetFamily} {r : Facet} {w : ℤ}
    (hw : w ∉ r.map e ∧ insert w (r.map e) ∈ F.image (fun f => f.map e)) :
    ∃ v, v ∉ r ∧ insert v r ∈ F ∧ e v = w := by
  obtain ⟨f, hf, he⟩ := mem_image.mp hw.2
  have hwm : w ∈ f.map e := he ▸ mem_insert_self w (r.map e)
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hwm
  have hvr : v ∉ r := fun h => hw.1 (mem_map.mpr ⟨v, h, rfl⟩)
  rw [← map_insert] at he
  exact ⟨v, hvr, (map_injective e he) ▸ hf, rfl⟩

private theorem mem_boundary_map_iff (e : ℤ ↪ ℤ) (F : FacetFamily) (r : Facet) :
    r.map e ∈ boundaryRidges (F.image fun f => f.map e) ↔ r ∈ boundaryRidges F := by
  simp only [mem_boundaryRidges_iff]
  have forward (v : ℤ) (hv : v ∉ r ∧ insert v r ∈ F) :
      e v ∉ r.map e ∧ insert (e v) (r.map e) ∈ F.image (fun f => f.map e) := by
    rw [← map_insert]
    refine ⟨?_, mem_image.mpr ⟨insert v r, hv.2, rfl⟩⟩
    intro h
    obtain ⟨u, hu, huv⟩ := mem_map.mp h
    exact hv.1 (e.injective huv ▸ hu)
  constructor
  · rintro ⟨w, hw, hu⟩
    obtain ⟨v, hv, hf, rfl⟩ := coface_map hw
    exact ⟨v, ⟨hv, hf⟩, fun u hu' => e.injective (hu (e u) (forward u hu'))⟩
  · rintro ⟨v, hv, hu⟩
    refine ⟨e v, forward v hv, ?_⟩
    intro w hw
    obtain ⟨u, hu', hf, rfl⟩ := coface_map hw
    exact congrArg e (hu u ⟨hu', hf⟩)

/-- Relabelling by an embedding commutes with the boundary-ridge construction. -/
theorem map_boundary (e : ℤ ↪ ℤ) (F : FacetFamily) :
    (boundaryRidges F).image (fun f => f.map e) = boundaryRidges (F.image fun f => f.map e) := by
  ext r
  constructor
  · intro hr
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hr
    exact (mem_boundary_map_iff e F s).mpr hs
  · intro hr
    obtain ⟨w, hw, -⟩ := mem_boundaryRidges_iff.mp hr
    obtain ⟨f, hf, he⟩ := mem_image.mp hw.2
    have hwm : w ∈ f.map e := he ▸ mem_insert_self w r
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hwm
    have hrMap : (f.erase v).map e = r := by
      rw [map_erase, he, erase_insert hw.1]
    exact mem_image.mpr ⟨f.erase v, (mem_boundary_map_iff e F (f.erase v)).mp (hrMap ▸ hr), hrMap⟩

end KiwiLean.Wave14_4

#print axioms KiwiLean.Wave14_4.facetLink_boundary
#print axioms KiwiLean.Wave14_4.map_boundary
