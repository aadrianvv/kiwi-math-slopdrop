module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotComap

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped Classical
variable {E : Type*} [Finite E]

omit [Finite E] in
theorem chart_factor_map {α β : Type*} (L : Matroid E) (f : β → E) (hf : Function.Injective f)
    (j : α ↪ β) (hL : L.E = range (f ∘ j)) :
    (L.comap (f ∘ j)).mapEmbedding j = L.comap f := by
  have H : L.E ⊆ range f := hL ▸ range_comp_subset_range _ _
  apply Matroid.ext_isBase
  · rw [comap_ground_eq]
    change j '' ((f ∘ j) ⁻¹' L.E) = f ⁻¹' L.E
    rw [hL,preimage_range, image_univ,range_comp, hf.preimage_image]
  · intro X _
    rw [mapEmbedding_isBase_iff,comap_base_range_iff _ _ (hf.comp j.injective) hL.le,
      comap_base_range_iff _ _ hf H]
    change (L.IsBase ((f ∘ j) '' (j ⁻¹' X)) ∧ X ⊆ range j) ↔ L.IsBase (f '' X)
    have D (hX : X ⊆ range j) : (f ∘ j) '' (j ⁻¹' X) = f '' X := by
      rw [image_comp, image_preimage_eq_of_subset hX]
    constructor
    · rintro ⟨hb,hX⟩
      exact D hX ▸ hb
    · intro hb
      have hX : X ⊆ range j := by
        intro x hx
        have K := hb.subset_ground ⟨x,hx,rfl⟩
        rw [hL] at K
        obtain ⟨i,hi⟩ := K
        exact ⟨i,hf hi⟩
      exact ⟨(D hX).symm ▸ hb,hX⟩

#print axioms chart_factor_map
end KiwiLean.Speyer.Structure
