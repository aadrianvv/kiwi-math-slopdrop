module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverRelabelTop
public import KiwiLean.SpeyerP2bcSupport.P2bReceiverSubdivisionData

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

def oldEmbed : E ↪ Option E := ⟨Option.some,Option.some_injective _⟩

omit [Fintype E] in
theorem marked_old_complement_image (F : Set E) : (markedOldSet F)ᶜ = Option.some '' Fᶜ := by
  ext i; cases i <;> simp [markedOldSet]

theorem marked_contract_eq_oldMap (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hg : N.E=univ) {F : Set E} (hF : C F) :
    (capMarkMatroid N C cut) ／ markedOldSet F =
      (N ／ F).mapEmbedding (oldEmbed : E ↪ Option E) := by
  let S := capMarkMatroid N C cut
  let M := (N ／ F).mapEmbedding (oldEmbed : E ↪ Option E)
  have rg : M.E=Option.some '' Fᶜ := by
    change Option.some '' (N ／ F).E =_
    rw [contract_ground,hg,compl_eq_univ_sdiff]
  have sg : (S ／ markedOldSet F).E=Option.some '' Fᶜ := by
    rw [contract_ground,capMarkMatroid_ground,←compl_eq_univ_sdiff,marked_old_complement_image]
  apply matroid_eq_of_zRanks (sg.trans rg.symm)
  intro Y hY
  have H := (subset_image_iff.mp (sg ▸ hY))
  obtain ⟨U,hu,h⟩ := H
  rw [←h,marked_contract_old_rank N C cut hF hu]
  change _ = zRank ((N ／ F).mapEmbedding (oldEmbed : E ↪ Option E)) (oldEmbed '' U)
  rw [zRank_mapEmbedding_image (N ／ F) (oldEmbed : E ↪ Option E) U]
  have K := zRank_contract_add N (hg ▸ subset_univ F) (show U⊆N.E\F from by
    rw [hg,←compl_eq_univ_sdiff]; exact hu)
  rw [union_comm U F] at K
  omega

theorem rankTop_disjointSum_clean_allow_empty (L R : Matroid E)
    (hd : Disjoint L.E R.E) (hc : cleanGround (L.disjointSum R hd)) :
    Cells.rankTop (L.disjointSum R hd)=Cells.rankTop L*Cells.rankTop R := by
  by_cases h : L.E.Nonempty ∧ R.E.Nonempty
  · exact rankTop_disjointSum_clean_explicit L R hd h.1 h.2 hc
  · rcases not_and_or.mp h with e|e
    · have hL : L.E=∅ := not_nonempty_iff_eq_empty.mp e
      have g : (L.disjointSum R hd).E=R.E := by rw [disjointSum_ground_eq,hL,empty_union]
      have hR : L.disjointSum R hd=R := by
        have K := restrict_disjointSum_right_explicit L R hd
        rwa [←g,restrict_ground_eq_self] at K
      rw [hR]
      have h : Cells.rankTop L=1 := by rw [Cells.rankTop,actualG,ite_eq_left hL,eRank_def,hL]; simp
      rw [h,one_mul]
    · have hR : R.E=∅ := not_nonempty_iff_eq_empty.mp e
      have g : (L.disjointSum R hd).E=L.E := by rw [disjointSum_ground_eq,hR,union_empty]
      have hL : L.disjointSum R hd=L := by
        have K := restrict_disjointSum_left_explicit L R hd
        rwa [←g,restrict_ground_eq_self] at K
      rw [hL]
      have h : Cells.rankTop R=1 := by rw [Cells.rankTop,actualG,ite_eq_left hR,eRank_def,hR]; simp
      rw [h,mul_one]

#print axioms marked_contract_eq_oldMap
end KiwiLean.Speyer.Structure.Penultimate
