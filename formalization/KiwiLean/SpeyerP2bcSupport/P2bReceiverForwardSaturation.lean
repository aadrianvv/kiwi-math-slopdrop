module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverExteriorMap

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem saturated_disjointSum_parts (L R : Matroid E) (hd : Disjoint L.E R.E)
    {D : Set E} (h : alwaysSaturated (L.disjointSum R hd) D) :
    alwaysSaturated L (D∩L.E) ∧ alwaysSaturated R (D∩R.E) := by
  classical
  let Q := L.disjointSum R hd
  have lg : D∩L.E⊆L.E := inter_subset_right
  have rg : D∩R.E⊆R.E := inter_subset_right
  have cc (A : Set E) (hA : L.IsBase A) (B : Set E) (hB : R.IsBase B) :
      zCard (A∩(D∩L.E))+zCard (B∩(D∩R.E))=zRank Q D := by
    have H := h.2 _ (base_disjointSum_union_explicit L R hd hA hB)
    have E' : (A∩(D∩L.E))∪(B∩(D∩R.E))=(A∪B)∩D := by
      ext x
      have l : x∈A→x∈L.E := fun xh=>hA.subset_ground xh
      have r : x∈B→x∈R.E := fun xh=>hB.subset_ground xh
      simp only [mem_union,mem_inter_iff]
      tauto
    have J := zCard_union (hd.mono (inter_subset_right.trans inter_subset_right :
      A∩(D∩L.E)⊆L.E) (inter_subset_right.trans inter_subset_right : B∩(D∩R.E)⊆R.E))
    rw [E',←zRank_eq_zCard_of_basis H] at J
    exact J.symm
  obtain ⟨A,hA⟩ := L.exists_isBase
  obtain ⟨B,hB⟩ := R.exists_isBase
  refine ⟨alwaysSaturated_of_const L lg (c:=zCard (A∩(D∩L.E))) (fun U hU=>?_),
    alwaysSaturated_of_const R rg (c:=zCard (B∩(D∩R.E))) (fun V hV=>?_ )⟩
  · have K := cc U hU B hB
    have H := cc A hA B hB
    omega
  · have K := cc A hA V hV
    have H := cc A hA B hB
    omega

theorem alwaysSaturated_disjointSum_of_parts (L R : Matroid E) (hd : Disjoint L.E R.E)
    {D : Set E} (hD : D⊆L.E∪R.E)
    (hL : alwaysSaturated L (D∩L.E)) (hR : alwaysSaturated R (D∩R.E)) :
    alwaysSaturated (L.disjointSum R hd) D := by
  let Q := L.disjointSum R hd
  apply alwaysSaturated_of_const Q (disjointSum_ground_eq.symm ▸ hD)
    (c:=zRank L (D∩L.E)+zRank R (D∩R.E))
  intro B hB
  have K := disjointSum_isBase_iff.mp hB
  have hl := zRank_eq_zCard_of_basis (hL.2 _ K.1)
  have hr := zRank_eq_zCard_of_basis (hR.2 _ K.2.1)
  have d : Disjoint ((B∩L.E)∩(D∩L.E)) ((B∩R.E)∩(D∩R.E)) :=
    hd.mono (inter_subset_right.trans inter_subset_right) (inter_subset_right.trans inter_subset_right)
  have H := zCard_union d
  have E' : ((B∩L.E)∩(D∩L.E))∪((B∩R.E)∩(D∩R.E))=B∩D := by
    ext x
    have h := @hD x
    simp only [mem_union,mem_inter_iff] at h ⊢
    tauto
  rw [E',←hl,←hr] at H
  exact H

#print axioms saturated_disjointSum_parts
#print axioms alwaysSaturated_disjointSum_of_parts
end KiwiLean.Speyer.Structure.Penultimate
