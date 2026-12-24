module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverForwardCell

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem recognized_receiver_zero_cell (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hAll : C (univ : Set E))
    {G : Set E} (hG : C G)
    (R : Matroid (Option E)) (hR : R.E=(markedOldSet G)ᶜ)
    (hd : Disjoint ((capMarkMatroid N C cut) ↾ markedOldSet G).E R.E)
    (hL : CircuitConnected ((capMarkMatroid N C cut) ↾ markedOldSet G))
    (hQ : cleanGround (((capMarkMatroid N C cut) ↾ markedOldSet G).disjointSum R hd))
    (A : Set {F : Set E // C F}) (hA : (⟨univ,hAll⟩ : {F : Set E // C F})∈A)
    (shape : matroidBasePolytope (((capMarkMatroid N C cut) ↾ markedOldSet G).disjointSum R hd)=
      closedActiveFace (matroidBasePolytope (freeMarked N))
        (fun F : {F : Set E // C F}=>freeMarkedHyperCut N F.val) A)
    (defect : ∀ D : Set E, D.Nonempty → Option.some '' D⊆R.E →
      (∀ B,R.IsBase B → R.IsBasis (B∩Option.some '' D) (Option.some '' D)) →
      zRank R (Option.some '' D)<zRank N D) :
    let P := matroidBasePolytope (freeMarked N)
    let L := fun F : {F : Set E // C F}=>freeMarkedHyperCut N F.val
    ∃ B : signedActiveLabels P L, A⊆B.val ∧
      matroidBasePolytope (((capMarkMatroid N C cut) ↾ markedOldSet G).disjointSum R hd) =
        closedActiveFace P L B.val := by
  intro P L
  let Q := ((capMarkMatroid N C cut) ↾ markedOldSet G).disjointSum R hd
  have sub : matroidBasePolytope Q ⊆ matroidBasePolytope (capMarkMatroid N C cut) := by
    intro x hx
    change x∈matroidBasePolytope Q at hx
    rw [shape] at hx
    rw [marked_full_anchor_specialized N C cut hAll]
    exact ⟨hx.1,singleton_subset_iff.mpr (hx.2 hA)⟩
  have hne : (matroidBasePolytope Q).Nonempty := by
    obtain ⟨B,hB⟩ := Q.exists_isBase
    exact ⟨baseVector B,baseVector_mem_polytope_iff.mpr hB⟩
  obtain ⟨x,hx⟩ := hne.intrinsicInterior (convex_convexHull ℝ _)
  have ix := marked_receiver_interior_of_exterior_defect N C cut hAll hG R hR hd hL hQ sub defect hx
  have K : x∈intrinsicInterior ℝ (closedActiveFace P L A) := shape ▸ hx
  have hEx := actual_receiver_active_face P L A ⟨_,hA⟩ K ix
  exact ⟨⟨activeLabels L x,hEx.2⟩,(intrinsicInterior_subset K).2,shape.trans hEx.1.symm⟩

#print axioms recognized_receiver_zero_cell
end KiwiLean.Speyer.Structure.Penultimate
