module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerSeriesActualBases

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped Classical
variable {E : Type*} [Finite E] {m n : ℕ}

omit [Finite E] in
theorem comap_base_range_iff {α : Type*} (M : Matroid E) (f : α → E)
    (hf : Function.Injective f) (hF : M.E ⊆ range f) (X : Set α) :
    (M.comap f).IsBase X ↔ M.IsBase (f '' X) := by
  rw [comap_isBase_iff,image_preimage_eq_of_subset hF,isBasis_ground_iff]
  simp [hf.injOn]
  intro H i hi
  exact H.subset_ground ⟨i,hi,rfl⟩

omit [Finite E] in
theorem comap_contract_pivot {k : ℕ} (M : Matroid E) (f : Fin k → E)
    (hf : Function.Injective f) (hF : M.E ⊆ range f) (r : Fin k) (hr : M.IsNonloop (f r)) :
    (M.comap f) ／ {r} = (M ／ {f r}).comap f := by
  have H : (M.comap f).IsNonloop r := (chart_nonloop M f r).mpr hr
  have hs : (M ／ {f r}).E ⊆ range f := by rw [contract_ground]; exact sdiff_subset.trans hF
  apply Matroid.ext_isBase
  · rw [contract_ground,comap_ground_eq,comap_ground_eq,contract_ground,preimage_sdiff]
    congr 1
    ext x
    exact hf.eq_iff.symm
  · intro X _
    rw [H.indep.contract_isBase_iff,comap_base_range_iff _ _ hf hs,hr.indep.contract_isBase_iff,
      comap_base_range_iff _ _ hf hF, image_union, image_singleton]
    simp only [disjoint_singleton_right]
    have K : f r∈f '' X ↔ r∈X := hf.mem_set_image
    rw [K]

theorem comap_series_cut {k : ℕ} (L R : Matroid E) (f : Fin k → E)
    (hf : Function.Injective f) (hL : L.E ⊆ range f) (hR : R.E ⊆ range f)
    (r : Fin k) (H : L.E ∩ R.E = {f r})
    (hp : ¬L.IsColoop (f r)) (hq : ¬R.IsColoop (f r)) :
    let M := L.comap f
    let N := R.comap f
    ∀ (H' : M.E ∩ N.E = {r}) (hp' : ¬M.IsColoop r) (hq' : ¬N.IsColoop r),
      (seriesJoin L R (f r) H hp hq).comap f = seriesJoin M N r H' hp' hq' := by
  intro M N H' hp' hq'
  have hS : (seriesJoin L R (f r) H hp hq).E ⊆ range f := by rw [seriesJoin_ground]; exact union_subset hL hR
  apply Matroid.ext_isBase
  · rw [comap_ground_eq,seriesJoin_ground,seriesJoin_ground,preimage_union]
    rfl
  · intro X _
    rw [comap_base_range_iff _ _ hf hS, seriesJoin_base, seriesJoin_base]
    constructor
    · rintro ⟨A,B,hA,hB,hn,hX⟩
      have EA := image_preimage_eq_of_subset (hA.subset_ground.trans hL)
      have EB := image_preimage_eq_of_subset (hB.subset_ground.trans hR)
      have ha := (comap_base_range_iff L f hf hL _).mpr (EA.symm ▸ hA)
      have hb := (comap_base_range_iff R f hf hR _).mpr (EB.symm ▸ hB)
      refine ⟨_,_,ha,hb,hn,?_⟩
      apply hf.image_injective
      rw [image_union,EA,EB,hX]
    · rintro ⟨A,B,hA,hB,hn,rfl⟩
      have hA' := (comap_base_range_iff L f hf hL _).mp hA
      have hB' := (comap_base_range_iff R f hf hR _).mp hB
      exact ⟨_,_,hA',hB',fun h => hn ⟨hf.mem_set_image.mp h.1,hf.mem_set_image.mp h.2⟩,image_union _ _ _⟩

#print axioms comap_contract_pivot
#print axioms comap_series_cut
end KiwiLean.Speyer.Structure
