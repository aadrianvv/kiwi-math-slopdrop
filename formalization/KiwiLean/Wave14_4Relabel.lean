module
public import KiwiLean.Wave14_4LinkOps
public import KiwiLean.Wave14_4Contraction

public section
namespace KiwiLean.Wave14_4
open Finset

theorem supportingFacets_of_relabel {F : FacetFamily} {r : ℕ} (e : ℤ ↪ ℤ)
    (hr : HasSupportingFacets r (mapFamily e F)) : HasSupportingFacets r F := by
  obtain ⟨p,hp⟩ := hr
  refine ⟨fun v => p (e v),?_⟩
  intro f hf
  have he : f.map e ∈ mapFamily e F := mem_image_of_mem _ hf
  obtain ⟨hi,L,hL,hstrict⟩ := hp _ he
  let lift (i : f) : f.map e := ⟨e i,mem_map_of_mem _ i.property⟩
  have inj : Function.Injective lift := fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
  refine ⟨hi.comp lift inj,L,fun v hv => hL _ (mem_map_of_mem _ hv),?_⟩
  intro v hv hnot
  obtain ⟨g,hg,hvg⟩ := mem_biUnion.mp hv
  apply hstrict
  · exact mem_biUnion.mpr ⟨g.map e,mem_image_of_mem _ hg,mem_map_of_mem _ hvg⟩
  · simpa using hnot

#print axioms supportingFacets_of_relabel
end KiwiLean.Wave14_4
