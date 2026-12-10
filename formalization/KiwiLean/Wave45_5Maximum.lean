module

public import KiwiLean.Wave45_5Geometry
public import KiwiLean.Wave45_5Plane

@[expose] public section
namespace KiwiLean.Wave45_5

open SimpleGraph

/-- Augment a simple planar graph on a fixed vertex set to a maximal planar
graph on that same set. No specialty assumption appears in this input. -/
def PlanarAugmentation : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 3 ≤ Fintype.card V →
    HasStraightLineDrawing G → ∃ T : SimpleGraph V, G ≤ T ∧ HasStraightLineDrawing T ∧
      Nat.card T.edgeSet = 3 * Fintype.card V - 6

/-- The possible specialty scores at a fixed edge count for graphs drawn
by simple continuous plane arcs. -/
def planarScores (m : ℕ) : Set ℕ :=
  {s | ∃ (V : Type) (_fV : Fintype V) (G : SimpleGraph V) (_dG : DecidableRel G.Adj),
    Planar G ∧ G.edgeFinset.card=m ∧ specialty G=s}

theorem greatest_of_connected_upper {m : ℕ} (hpos : 0 < m)
    (fary : FaryStraightening) (join : ComponentJoinPlanar)
    (upper : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      HasStraightLineDrawing G → G.Connected → G.edgeFinset.card=m → specialty G ≤ answer m)
    (witness : ∃ (V : Type) (_fV : Fintype V) (G : SimpleGraph V) (_dG : DecidableRel G.Adj),
      HasStraightLineDrawing G ∧ G.edgeFinset.card=m ∧ specialty G=answer m) :
    IsGreatest (planarScores m) (answer m) := by
  constructor
  · obtain ⟨V,_,G,_,hd,hm,hs⟩ := witness
    exact ⟨V,_,G,_,planar_of_straight hd,hm,hs⟩
  · rintro s ⟨V,_,G,_,hd,hm,rfl⟩
    classical
    have he : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e,he⟩ := he
    obtain ⟨x,y⟩ := e
    let _ : Nonempty V := ⟨x⟩
    exact (specialty_le_join G).trans (upper _ (joinedGraph G) (join _ G (fary _ G hd))
      (joined_connected G) ((joined_count G).trans hm))

#print axioms greatest_of_connected_upper
end KiwiLean.Wave45_5
