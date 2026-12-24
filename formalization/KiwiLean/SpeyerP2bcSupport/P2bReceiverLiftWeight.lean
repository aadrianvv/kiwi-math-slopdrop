module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverMarkedAppendable
public import KiwiLean.SpeyerP2bcSupport.P2bReceiverChartContraction

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem sender_lift_weight (N : Matroid E) (ng : N.E=univ) {F : Set E}
    (P : Matroid (Option F)) (pg : P.E=univ) (pc : cleanGround P)
    (rc : cleanGround (N ／ F)) (hc : cleanGround (senderLiftMatroid N P pg ng)) :
    Cells.rankTop (senderLiftMatroid N P pg ng)=Cells.rankTop P*Cells.rankTop (N ／ F) := by
  let f : Option F ↪ Option E := ⟨markSubtypeMap F,markSubtypeMap_injective F⟩
  let L := P.mapEmbedding f
  let R := (N ／ F).mapEmbedding (oldEmbed : E ↪ Option E)
  have he : ∃ d : Disjoint L.E R.E, senderLiftMatroid N P pg ng=L.disjointSum R d := by
    unfold senderLiftMatroid
    exact ⟨_,rfl⟩
  obtain ⟨d,h⟩ := he
  rw [h] at hc ⊢
  rw [rankTop_disjointSum_clean_allow_empty L R d hc,
    rankTop_mapEmbedding_all_clean P f pc,rankTop_mapEmbedding_all_clean _ oldEmbed rc]

#print axioms sender_lift_weight
end KiwiLean.Speyer.Structure.Penultimate
