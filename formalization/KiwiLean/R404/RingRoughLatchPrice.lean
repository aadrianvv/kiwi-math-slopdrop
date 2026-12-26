import KiwiLean.R404.RingRoughLatchBits

/-! Scalar joint prices of increasing tests in single rectangles
imply the corresponding prices in all the rooms. One countable list
of rectangle tests suffices for each finite family. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
theorem RoomSignal.boxes {E : Signal} (charts : DomainCharts) (h : RoomSignal E) :
    ∃ S : Set Signal, S.Countable ∧ (∀ D ∈ S, RectBit D) ∧
      ∀ G, (∀ n, MeasurePreserving (G n) uniform (siteLaw critical)) →
        (∀ D ∈ S, Reads G D) → Reads G E := by
  obtain ⟨R,t,pat,rfl⟩ := h
  rcases pat with cart|⟨v,elbow⟩
  · refine ⟨{R.vote t},countable_singleton _,?_,fun _ _ ok => ok _ rfl⟩
    rintro _ rfl
    exact ⟨R,t,cart,rfl⟩
  let L := Classical.choice R.latch_exists
  refine ⟨L.tests v,L.countable v,fun _ h => h.1,?_⟩
  intro G law haveAll
  have sm := L.from_rectangles charts law elbow haveAll
  unfold Room.vote
  split
  · exact sm
  exact sm.neg
end Banks
open Banks

def BoxPrices := PositivePrices {D | RectBit D}

theorem BoxPrices.rooms (charts : DomainCharts) (read : BoxPrices) : RoomPrices := by
  intro F sub
  choose L small valid step using fun i : F => RoomSignal.boxes charts (sub _ i.property)
  let T := ⋃ i, L i
  have ct : T.Countable := countable_iUnion small
  have ok (E) (h : E ∈ T) : RectBit E := by
    obtain ⟨i,mem⟩ := mem_iUnion.mp h
    exact valid i E mem
  have joint : PositivePrices T := fun S sm => read S (fun _ h => ok _ (sm _ h))
  obtain ⟨G,law,haveAll⟩ := sample_prices joint ct (fun _ h => (ok _ h).room.measurable)
  have f (E) (h : E ∈ F) : Reads G E :=
    step ⟨E,h⟩ G law (fun D d => haveAll D (mem_iUnion.mpr ⟨_,d⟩))
  exact prices_of_reads (S:=↑F) (fun _ h => RoomSignal.measurable (sub _ h)) law f F (fun _ h => h)

#print axioms BoxPrices.rooms
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
