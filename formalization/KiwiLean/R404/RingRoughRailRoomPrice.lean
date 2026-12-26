import KiwiLean.R404.RingRoughRailRoom

/-! It is enough to have ordinary prices for unpainted rectangles and
three-quarter rooms. One finite family of such tests suffices for
each finite family of leaves, even at a diagonal pinch. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def RoomSignal (E : Signal) :=
  ∃ (R : Room) (m : Quadrant → Bool), Ordinary m ∧ E = R.vote m

theorem RoomSignal.measurable {E : Signal} (h : RoomSignal E) (n : ℕ) :
    MeasurableSet (E n) := by
  obtain ⟨R,m,_,rfl⟩ := h
  exact R.measurable m n

theorem RoomSignal.increasing {E : Signal} (h : RoomSignal E) (n : ℕ) :
    Monotone (fun u => u ∈ E n) := by
  obtain ⟨R,m,_,rfl⟩ := h
  exact R.increasing m n

theorem Leaf.room {E : Signal} (h : Leaf E) : ∃ R : Room, ∀ G,
    (∀ n, MeasurePreserving (G n) uniform (siteLaw critical)) →
    (∀ m, Ordinary m → Reads G (R.vote m)) → Reads G E := by
  obtain ⟨A,w,p,q,b,a,r,s,x,y,g,rfl⟩ := h
  obtain ⟨c,piv,eq⟩ := pattern a r s x y
  let R : Room := ⟨w,c,p,q,b,piv,⟨x.rated,x.live,x.long,x.clearX,x.clearY⟩,
    ⟨y.rated,y.live,y.long,y.clearX,y.clearY⟩,g⟩
  refine ⟨R,?_⟩
  intro G law haveAll
  have sm : Reads G (passage A w p q b) := by
    apply (R.reads (table A w) law haveAll).congr
    filter_upwards [eq] with n he
    simp only [Room.cross,R,crossPiece,passage,he]
  unfold votePass
  split
  · exact sm
  exact sm.neg

end Banks
open Banks

def RoomPrices := PositivePrices {D | RoomSignal D}

theorem RoomPrices.leaves (read : RoomPrices) : LeafPrices := by
  intro F sub
  choose R step using fun i : F => Leaf.room (sub _ i.property)
  let T := ⋃ i, (R i).vote '' {m | Ordinary m}
  have ct : T.Countable := countable_iUnion fun i => (Set.toFinite _).countable.image _
  have ok (E) (h : E ∈ T) : RoomSignal E := by
    obtain ⟨i,mem⟩ := mem_iUnion.mp h
    obtain ⟨m,hm,rfl⟩ := mem
    exact ⟨R i,m,hm,rfl⟩
  have joint : PositivePrices T := fun S sm => read S (fun _ h => ok _ (sm _ h))
  obtain ⟨G,law,haveAll⟩ := sample_prices joint ct (fun _ h => (ok _ h).measurable)
  have f (E) (h : E ∈ F) : Reads G E :=
    step ⟨E,h⟩ G law (fun m hm => haveAll _ (mem_iUnion.mpr ⟨_,m,hm,rfl⟩))
  exact prices_of_reads (S:=↑F) (fun _ h => Leaf.measurable (sub _ h)) law f F (fun _ h => h)

#print axioms RoomPrices.leaves
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
