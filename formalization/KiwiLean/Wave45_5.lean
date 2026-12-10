module

public import KiwiLean.Wave45_5Maximum
public import KiwiLean.Wave45_5Large
public import KiwiLean.Wave45_5ResidualProfiles
public import KiwiLean.Wave45_5Witness

/-! Sah–Sawhney Question 24 for simple finite graphs drawn in the plane.
The published geometric inputs and the finite replay are explicit arguments. -/

@[expose] public section
namespace KiwiLean.Wave45_5

/-- Schmeichel–Hakimi, Theorem 2, in the sole degree-sequence case needed
here: twelve vertices of degree five and one of degree four. -/
def SchmeichelHakimiObstruction : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    HasStraightLineDrawing G → ¬ EndpointForbiddenProfile G

/-- Structural inputs from planar graph theory and exhaustion of the list of
sphere triangulations. The finite numerical checks are separate. -/
structure PlanarInputs : Prop where
  straightening : FaryStraightening
  onePointUnion : ComponentJoinPlanar
  euler : PlanarEuler
  augmentation : PlanarAugmentation
  triangulations : TriangulationCatalogueComplete
  forbiddenDegrees : SchmeichelHakimiObstruction

theorem connected_specialty_upper (geometry : PlanarInputs) (scan : CatalogueReplay)
    (profiles : FiniteProfileCheck) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : HasStraightLineDrawing G) (hc : G.Connected)
    (hrange : InRange G.edgeFinset.card) : specialty G ≤ answer G.edgeFinset.card := by
  classical
  obtain ⟨hmin,hmax,hskip⟩ := hrange
  have he := eulerCap_of_drawing G geometry.euler hd
  by_cases hsmall : G.edgeFinset.card ≤ 29
  · have hn := minimum_order_le_card G he hmin
    change minimumOrder G.edgeFinset.card ≤ Fintype.card V at hn
    rcases hn.eq_or_lt with h | h
    · have h3 : 3 ≤ Fintype.card V := by unfold minimumOrder at h; omega
      obtain ⟨T,hsub,hdT,hT⟩ := geometry.augmentation V G h3 hd
      have hcard : T.edgeFinset.card = 3 * minimumOrder G.edgeFinset.card - 6 := by
        rw [h,SimpleGraph.edgeFinset_card,← Nat.card_eq_fintype_card]
        exact hT
      exact (minimal_catalogue_upper geometry.triangulations scan h.symm hdT hmin hsmall hsub hcard rfl).trans
        (minimalAnswer_le_answer _)
    · exact specialty_le_answer_of_larger_order G geometry.triangulations scan profiles hd hc he hmin hsmall h
  · exact endpoint_upper G he hc (by omega) (fun _ => geometry.forbiddenDegrees V G hd)

private theorem answer_attained {m : ℕ} (hm : InRange m) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      HasStraightLineDrawing G ∧ G.edgeFinset.card=m ∧ specialty G=answer m := by
  obtain ⟨n,G,dec,hd,he,hs⟩ := exists_planar_witness hm
  exact ⟨Fin n,inferInstance,G,dec,hd,he,hs⟩

/-- The first endpoint uses the geometric reduction and Euler's inequality. -/
theorem exact_planar_specialty31 (fary : FaryStraightening) (join : ComponentJoinPlanar)
    (eu : PlanarEuler) : IsGreatest (planarScores 31) 151 := by
  apply greatest_of_connected_upper (m:=31) (by decide) fary join _ (answer_attained (by unfold InRange; decide))
  intro V _ _ G _ hd hc hm
  exact endpoint31_upper G (eulerCap_of_drawing G eu hd) hc hm

/-- The second endpoint additionally uses the published degree obstruction. -/
theorem exact_planar_specialty32 (fary : FaryStraightening) (join : ComponentJoinPlanar)
    (eu : PlanarEuler) (obstruction : SchmeichelHakimiObstruction) :
    IsGreatest (planarScores 32) 155 := by
  apply greatest_of_connected_upper (m:=32) (by decide) fary join _ (answer_attained (by unfold InRange; decide))
  intro V _ _ G _ hd hc hm
  exact endpoint32_upper G (eulerCap_of_drawing G eu hd) hc hm (obstruction _ G hd)

/-- The answer for all 22 requested edge counts is an attained maximum over
actual finite simple graphs with continuous planar drawings. -/
theorem exact_planar_specialty (geometry : PlanarInputs) (scan : CatalogueReplay)
    (profiles : FiniteProfileCheck) {m : ℕ} (hm : InRange m) :
    IsGreatest (planarScores m) (answer m) := by
  apply greatest_of_connected_upper (show 0<m by have := hm.1; omega) geometry.straightening geometry.onePointUnion
  · intro V _ _ G _ hd hc hcount
    simpa only [hcount] using connected_specialty_upper geometry scan profiles G hd hc (hcount ▸ hm)
  · exact answer_attained hm

#print axioms exact_planar_specialty31
#print axioms exact_planar_specialty32
#print axioms connected_specialty_upper
#print axioms exact_planar_specialty
end KiwiLean.Wave45_5
