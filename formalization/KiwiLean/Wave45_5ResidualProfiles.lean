module

public import KiwiLean.Wave45_5Geometry
public import KiwiLean.Wave45_5Residual

/-! The three larger-order exceptions passed from the degree replay to the
attachment catalogue. Each catalogue use is on the actual induced core. -/

@[expose] public section
namespace KiwiLean.Wave45_5

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The residual profiles satisfy the final table, using the exact attachment
checks on saturated cores of orders 9, 10, and 11. -/
theorem specialty_le_answer_of_residual
    (hCover : TriangulationCatalogueComplete) (hReplay : CatalogueReplay)
    (hDraw : HasStraightLineDrawing G) (hConn : G.Connected)
    (hProfile : ResidualProfile G.edgeFinset.card (degreeProfile G)) :
    specialty G ≤ answer G.edgeFinset.card := by
  rcases residualProfile_decomposition G hConn hProfile with
    ⟨hm,u,w,a,b,hn,he,⟨iso⟩⟩ | ⟨hm,u,w,a,b,hn,he,⟨iso⟩⟩ | ⟨hm,h⟩
  · have hd : HasStraightLineDrawing (residualCore G u w) :=
      drawing_induce hDraw (residualVertices u w : Set V)
    have hn' : Fintype.card (residualVertices u w) = 9 := by simpa only [Fintype.card_coe] using hn
    have hs := twoLeaves23_catalogue_upper hCover hReplay (residualCore G u w) hn' hd he a b
    rw [specialty_iso iso] at hs
    rw [hm]
    exact hs
  · have hd : HasStraightLineDrawing (residualCore G u w) :=
      drawing_induce hDraw (residualVertices u w : Set V)
    have hn' : Fintype.card (residualVertices u w) = 10 := by simpa only [Fintype.card_coe] using hn
    have hs := twoLeaves26_catalogue_upper hCover hReplay (residualCore G u w) hn' hd he a b
    rw [specialty_iso iso] at hs
    rw [hm]
    exact hs
  · rw [hm]
    rcases h with hs | ⟨u,w,a,hn,he,⟨iso⟩⟩
    · exact hs.trans (by decide)
    · have hd : HasStraightLineDrawing (residualCore G u w) :=
        drawing_induce hDraw (residualVertices u w : Set V)
      have hn' : Fintype.card (residualVertices u w) = 11 := by simpa only [Fintype.card_coe] using hn
      have hs := pendant29_catalogue_upper hCover hReplay (residualCore G u w) hn' hd he a
      rw [specialty_iso iso] at hs
      exact hs.trans (by decide)

/-- The numerical replay and the exact residual attachment cases cover all
connected graphs for which the order exceeds the minimum allowed by Euler's bound. -/
theorem specialty_le_answer_of_larger_order
    (hCover : TriangulationCatalogueComplete) (hReplay : CatalogueReplay)
    (hCheck : FiniteProfileCheck) (hDraw : HasStraightLineDrawing G)
    (hConn : G.Connected) (hEuler : EulerCap G)
    (hm₁ : 10 ≤ G.edgeFinset.card) (hm₂ : G.edgeFinset.card ≤ 29)
    (hn : minimumOrder G.edgeFinset.card < Fintype.card V) :
    specialty G ≤ answer G.edgeFinset.card := by
  rcases specialty_le_minimalAnswer_or_residual G hCheck hConn hEuler hm₁ hm₂ hn with h | h
  · exact h.trans (minimalAnswer_le_answer _)
  · exact specialty_le_answer_of_residual G hCover hReplay hDraw hConn h

#print axioms specialty_le_answer_of_residual
#print axioms specialty_le_answer_of_larger_order

end KiwiLean.Wave45_5
