module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerSeriesConstruction

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped Classical
variable {E : Type*} [Finite E]

def parallelMerge (p : E) (U V : Set E) : Set E :=
  ((U∪V) \ {p}) ∪ (U∩V)

omit [Finite E] in
theorem parallel_complement_merged {A B U V : Set E} {p : E} (h : A∩B={p})
    (hU : U⊆A) (hV : V⊆B) :
    (A∪B) \ ((A\U)∪(B\V)) = parallelMerge p U V := by
  ext x
  have Ho : x∈A → x∈B → x=p := fun a b => by
    have H : x∈A∩B := ⟨a,b⟩
    rwa [h,mem_singleton_iff] at H
  have Hp (hx : x=p) : x∈A ∧ x∈B := by
    have H : x∈A∩B := h.symm ▸ (mem_singleton_iff.mpr hx)
    exact H
  simp only [parallelMerge,mem_sdiff,mem_union,mem_singleton_iff,mem_inter_iff]
  have hUA : x∈U → x∈A := fun hx => hU hx
  have hVB : x∈V → x∈B := fun hx => hV hx
  tauto

theorem parallelJoin_base (A B : Matroid E) (p : E) (h : A.E ∩ B.E={p})
    (hA : A.IsNonloop p) (hB : B.IsNonloop p) (X : Set E) :
    (parallelJoin A B p h hA hB).IsBase X ↔
      ∃ U V, A.IsBase U ∧ B.IsBase V ∧ (p∈U ∨ p∈V) ∧ X=parallelMerge p U V := by
  let S := (parallelJoin A B p h hA hB)✶
  have hS : S.E=A.E∪B.E := rfl
  have hSBase (D : Set E) : S.IsBase D ↔ seriesBaseFamily A✶ B✶ p D := by
    dsimp [S,parallelJoin]
    rw [dual_dual]
    exact Iff.rfl
  have hInv : S✶ = parallelJoin A B p h hA hB := dual_dual _
  rw [←hInv,dual_isBase_iff',hS,hSBase]
  constructor
  · rintro ⟨⟨U',V',hU',hV',hp,r⟩,hX⟩
    let U := A.E\U'
    let V := B.E\V'
    have hU : A.IsBase U := (dual_isBase_iff'.mp hU').1
    have hV : B.IsBase V := (dual_isBase_iff'.mp hV').1
    have H' : A.E\U = U' := sdiff_sdiff_cancel_left hU'.subset_ground
    have K' : B.E\V = V' := sdiff_sdiff_cancel_left hV'.subset_ground
    refine ⟨U,V,hU,hV,?_,?_⟩
    · change (p∈A.E ∧ p∉U') ∨ (p∈B.E ∧ p∉V')
      have hPa := hA.mem_ground
      have hPb := hB.mem_ground
      tauto
    · rw [←parallel_complement_merged h hU.subset_ground hV.subset_ground,H',K',←r,
        sdiff_sdiff_cancel_left hX]
  · rintro ⟨U,V,hU,hV,hp,rfl⟩
    let U' := A.E\U
    let V' := B.E\V
    have hU' : A✶.IsBase U' := hU.compl_isBase_dual
    have hV' : B✶.IsBase V' := hV.compl_isBase_dual
    have G : U'∪V'⊆A.E∪B.E := union_subset_union sdiff_subset sdiff_subset
    refine ⟨⟨U',V',hU',hV',?_,?_⟩,?_⟩
    · change ¬ ((p∈A.E ∧ p∉U) ∧ (p∈B.E ∧ p∉V))
      tauto
    · rw [←parallel_complement_merged h hU.subset_ground hV.subset_ground,sdiff_sdiff_cancel_left G]
    · rw [←parallel_complement_merged h hU.subset_ground hV.subset_ground]
      exact sdiff_subset

#print axioms parallelJoin_base
end KiwiLean.Speyer.Structure
