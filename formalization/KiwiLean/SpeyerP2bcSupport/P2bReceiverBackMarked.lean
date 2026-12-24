module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverBackwardBases
public import KiwiLean.SpeyerP2bcSupport.P2bReceiverInteriorRecognize

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

omit [Fintype E] in
theorem markedOldSet_inter (F G : Set E) :
    markedOldSet F ∩ markedOldSet G = markedOldSet (F∩G) := by
  ext i; cases i <;> simp [markedOldSet]
omit [Fintype E] in
theorem markedOldSet_union (F G : Set E) :
    markedOldSet F ∪ markedOldSet G = markedOldSet (F∪G) := by
  ext i; cases i <;> simp [markedOldSet]

theorem marked_cut_rank_old (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) {F : Set E} (hF : C F) :
    zRank (capMarkMatroid N C cut) (markedOldSet F)=zRank N F := by
  rw [capMarkMatroid_rank,markedRank]
  have e : Option.some ⁻¹' (markedOldSet F)=F := by ext i; simp [markedOldSet]
  rw [e]
  simp [hF]

theorem recover_marked_sender_bases (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hAll : C (univ : Set E))
    (y : Option E→ℝ) (hy : y∈matroidBasePolytope (freeMarked N)) (hp : y none<1)
    (A : Set {G : Set E // C G})
    (act : activeLabels (fun G : {G : Set E // C G}=>freeMarkedHyperCut N G.val) y=A)
    (hA : (⟨univ,hAll⟩ : {G : Set E // C G})∈A)
    (F : {G : Set E // C G}) (hF : F∈A)
    (L Q : Matroid (Option E)) (hL : L.E=markedOldSet F.val)
    (d : Disjoint L.E ((capMarkMatroid N C cut) ／ markedOldSet F.val).E)
    (hQL : Q=L.disjointSum ((capMarkMatroid N C cut) ／ markedOldSet F.val) d)
    (hQ : matroidBasePolytope Q=closedActiveFace (matroidBasePolytope (freeMarked N))
      (fun G : {G : Set E // C G}=>freeMarkedHyperCut N G.val) A) :
    ∀ B,L.IsBase B ↔ ((capMarkMatroid N C cut) ↾ markedOldSet F.val).IsBase B ∧
      ∀ G∈A, G.val⊆F.val → ((capMarkMatroid N C cut) ↾ markedOldSet F.val).IsBasis
        (B∩markedOldSet G.val) (markedOldSet G.val) := by
  let S := capMarkMatroid N C cut
  let X := markedOldSet F.val
  let J := A
  let s (G : J) := markedOldSet G.val.val
  have actOld (G : {G : Set E // C G}) (hG : G∈A) : G.val∈oldActiveLabels N C y := by
    exact ⟨G.property,(markedActiveLabel_iff N C G y).mp (act.symm ▸ hG)⟩
  have H (G : J) := oldActiveLabels_closed N C hAll cut y hy hp
    (actOld F hF) (actOld G.val G.property)
  have mod (G : J) : zRank S X+zRank S (s G)=zRank S (X∩s G)+zRank S (X∪s G) := by
    change zRank S (markedOldSet F.val)+zRank S (markedOldSet G.val.val) =
      zRank S (markedOldSet F.val∩markedOldSet G.val.val) +
        zRank S (markedOldSet F.val∪markedOldSet G.val.val)
    rw [markedOldSet_inter,markedOldSet_union,
      marked_cut_rank_old N C cut F.property,marked_cut_rank_old N C cut G.val.property,
      marked_cut_rank_old N C cut (H G).1.1,marked_cut_rank_old N C cut (H G).2.1.1]
    exact (H G).2.2
  have basis (B : Set (Option E)) : Q.IsBase B ↔ S.IsBase B ∧ S.IsBasis (B∩X) X ∧
      ∀ G : J,S.IsBasis (B∩s G) (s G) := by
    rw [marked_zero_cell_base_iff N C cut hAll A hA Q hQ]
    constructor
    · exact fun h=>⟨h.1,h.2 F hF,fun G=>h.2 G.val G.property⟩
    · exact fun h=>⟨h.1,fun G hG=>h.2.2 ⟨G,hG⟩⟩
  have gs : S.E=univ := capMarkMatroid_ground _ _ _
  have K := recover_active_sender_bases S L Q X (gs ▸ subset_univ _) s (fun _=>gs ▸ subset_univ _)
    mod hL d hQL basis
  intro B
  rw [K B]
  refine and_congr_right (fun _=>?_ )
  constructor
  · intro h G hG gs
    have e : X∩s ⟨G,hG⟩=markedOldSet G.val := by rw [markedOldSet_inter,inter_eq_right.mpr gs]
    simpa only [e] using h ⟨G,hG⟩
  · intro h G
    let T : {G : Set E // C G} := ⟨F.val∩G.val.val,(H G).1.1⟩
    have HT : T∈A := act ▸ (markedActiveLabel_iff N C T y).mpr (H G).1.2
    have JJ := h T HT inter_subset_left
    change (S ↾ X).IsBasis (B∩markedOldSet (F.val∩G.val.val)) (markedOldSet (F.val∩G.val.val)) at JJ
    rw [←markedOldSet_inter] at JJ
    exact JJ

#print axioms recover_marked_sender_bases
end KiwiLean.Speyer.Structure.Penultimate
