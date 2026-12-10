module
public import KiwiLean.Wave14_4Boundary

@[expose] public section
namespace KiwiLean.Wave14_4
open Finset

/-- Insert two unused absolute labels at the beginning of the surviving link. -/
def padShift : ℤ ↪ ℤ where
  toFun x := if x > 0 then x+2 else if x < 0 then x-2 else 0
  inj' := by intro x y h; dsimp only at h; split_ifs at h <;> omega

def mapFamily (e : ℤ ↪ ℤ) (F : FacetFamily) : FacetFamily := F.image (fun f => f.map e)
noncomputable def shiftFamily (F : FacetFamily) := mapFamily padShift F

def paddingFace (wide sign : Bool) : Facet :=
  let p : Facet := if wide then {1,2,-3,4} else {1,2}
  if sign then p else p.map negEmbedding

def PadRel (wide narrow : FacetFamily) : Prop := ∀ sign : Bool,
  facetLink (paddingFace true sign) wide = shiftFamily (facetLink (paddingFace false sign) narrow)

@[simp] theorem negEmbedding_apply (v : ℤ) : negEmbedding v = -v := rfl

theorem padShift_apply (v : ℤ) : padShift v = (if v > 0 then v+2 else if v < 0 then v-2 else 0) := rfl

theorem padShift_neg (v : ℤ) : padShift (-v) = -(padShift v) := by
  simp only [padShift,Function.Embedding.coeFn_mk]
  split_ifs <;> omega

theorem padShift_nat {n : ℕ} (hn : 0 < n) : padShift (n:ℤ) = ((n+2:ℕ):ℤ) := by
  rw [padShift_apply,ite_eq_left (by omega)]
  omega

theorem facetLink_sdiff (A : Facet) (F G : FacetFamily) :
    facetLink A (F \ G) = facetLink A F \ facetLink A G := by
  ext f
  simp only [mem_facetLink_iff_disjoint_union,mem_sdiff]
  tauto

theorem facetLink_map (e : ℤ ↪ ℤ) (A : Facet) (F : FacetFamily) :
    facetLink (A.map e) (mapFamily e F) = mapFamily e (facetLink A F) := by
  ext f
  simp only [mapFamily,mem_facetLink,mem_image]
  constructor
  · rintro ⟨_,⟨g,hg,rfl⟩,hA,rfl⟩
    exact ⟨g\A,⟨g,hg,(map_subset_map.mp hA),rfl⟩,map_sdiff _ _⟩
  · rintro ⟨_,⟨g,hg,hA,rfl⟩,rfl⟩
    exact ⟨g.map e,⟨g,hg,rfl⟩,map_subset_map.mpr hA,(map_sdiff _ _).symm⟩

private theorem neg_neg_finset (A : Facet) : (A.map negEmbedding).map negEmbedding = A := by
  ext x
  simp only [mem_map,negEmbedding_apply]
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    simpa using hv
  · intro hx
    exact ⟨-x,⟨x,hx,rfl⟩,neg_neg x⟩

private theorem padding_neg (wide sign : Bool) :
    (paddingFace wide (!sign)).map negEmbedding = paddingFace wide sign := by
  cases sign <;> simp [paddingFace,neg_neg_finset]

theorem shift_negate (F : FacetFamily) : negateFacets (shiftFamily F) = shiftFamily (negateFacets F) := by
  have he : padShift.trans negEmbedding = negEmbedding.trans padShift := by
    ext v
    exact (padShift_neg v).symm
  simp only [negateFacets,shiftFamily,mapFamily,image_image,Function.comp_def,map_map,he]

theorem pad_empty : PadRel ∅ ∅ := by
  intro s
  simp [facetLink,shiftFamily,mapFamily]

theorem pad_union {G F H E : FacetFamily} (h : PadRel G F) (i : PadRel H E) :
    PadRel (G∪H) (F∪E) := by
  intro s
  rw [facetLink_union,facetLink_union,h s,i s]
  simp [shiftFamily,mapFamily,image_union]

theorem pad_sdiff {G F H E : FacetFamily} (h : PadRel G F) (i : PadRel H E) :
    PadRel (G\H) (F\E) := by
  intro s
  rw [facetLink_sdiff,facetLink_sdiff,h s,i s]
  exact (image_sdiff _ _ (map_injective padShift)).symm

theorem pad_negate {G F : FacetFamily} (h : PadRel G F) :
    PadRel (negateFacets G) (negateFacets F) := by
  intro s
  change facetLink _ (mapFamily negEmbedding G) = shiftFamily (facetLink _ (mapFamily negEmbedding F))
  rw [←padding_neg true s,←padding_neg false s,facetLink_map,facetLink_map,h (!s)]
  exact shift_negate _

private theorem outside_padding {v : ℤ} (hv : 2 < v.natAbs) (sign : Bool) :
    v ∉ paddingFace false sign ∧ padShift v ∉ paddingFace true sign := by
  cases sign <;> simp [paddingFace,padShift_apply] <;> split_ifs <;> omega

theorem pad_cone {G F : FacetFamily} (h : PadRel G F) {v : ℤ} (hv : 2 < v.natAbs) :
    PadRel (coneFacets G (padShift v)) (coneFacets F v) := by
  intro s
  rw [facetLink_cone (outside_padding hv s).2 _,facetLink_cone (outside_padding hv s).1 _,h s]
  simp only [coneFacets,shiftFamily,mapFamily,image_image,Function.comp_def,map_insert]

theorem pad_boundary {G F : FacetFamily} (h : PadRel G F) :
    PadRel (boundaryRidges G) (boundaryRidges F) := by
  intro s
  rw [facetLink_boundary,facetLink_boundary,h s]
  exact (map_boundary padShift _).symm

theorem pad_grow {G F H E : FacetFamily} (h : PadRel G F) (b : PadRel H E)
    {n : ℕ} (hn : 2 < n) : PadRel (growFacets G H (n+2)) (growFacets F E n) := by
  have hp := pad_cone (pad_boundary b) (v := (n:ℤ)) (by simpa using hn)
  have hm := pad_cone (pad_negate (pad_boundary b)) (v := -(n:ℤ)) (by simpa using hn)
  rw [padShift_nat (by omega)] at hp
  rw [padShift_neg,padShift_nat (by omega)] at hm
  exact pad_union (pad_union (pad_sdiff (pad_sdiff h b) (pad_negate b)) hp) hm

#print axioms pad_grow
end KiwiLean.Wave14_4
