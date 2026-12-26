import KiwiLean.R404.RingRoughLatchOpposite

/-! A child can be read from its scalar rectangular observation
whenever its terminals have the required geometry. Only genuine
rectangular observations appear in the countable input list. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def RectBit (E : Signal) :=
  ∃ (R : Room) (m : Quadrant → Bool), cartesianPattern m ∧ E = R.vote m

theorem RectBit.room {E : Signal} (h : RectBit E) : RoomSignal E := by
  obtain ⟨R,m,p,rfl⟩ := h
  exact ⟨R,m,.inl p,rfl⟩

namespace Room.Latch
variable {R : Room} (L : R.Latch)
def source (v : Quadrant) (m : ℕ) : Slot (L.Label m) → Tile
  | .inl _ => R.p
  | .inr (.inl _) => R.p
  | .inr (.inr (.inl i)) => L.patch v m i
  | .inr (.inr (.inr (i,_))) => L.patch v m i

def sink (v : Quadrant) (m : ℕ) : Slot (L.Label m) → Tile
  | .inl _ => R.q
  | .inr (.inl i) => L.patch v m i
  | .inr (.inr (.inl _)) => R.q
  | .inr (.inr (.inr (_,j))) => L.patch v m j

def child (v : Quadrant) (m : ℕ) (j : Slot (L.Label m)) :=
  R.query v (childSide Prod.fst j) (L.source v m j) (L.sink v m j)

def ballot (v : Quadrant) (m : ℕ) (j : Slot (L.Label m)) : Signal :=
  if R.b then L.child v m j else fun n => (L.child v m j n)ᶜ

def tests (v : Quadrant) := {E | RectBit E ∧ ∃ m j, E = L.ballot v m j}

theorem countable (v : Quadrant) : (L.tests v).Countable := by
  apply (countable_range (fun i : Σ m, Slot (L.Label m) => L.ballot v i.1 i.2)).mono
  rintro E ⟨_,m,j,rfl⟩
  exact ⟨⟨m,j⟩,rfl⟩

variable {v : Quadrant} {m : ℕ} {G : ℕ → ℝ → Config}

theorem remote_child (mp : 0 < m) (clr : Clear R v m)
    (work : ∀ E ∈ L.tests v, Reads G E)
    (j : Slot (L.Label m)) (far : Remote (L.source v m j) (L.sink v m j)) :
    Reads G (L.child v m j) := by
  have ports : R.Port (L.source v m j) ∧ R.Port (L.sink v m j) := by
    rcases j with b|i|i|⟨i,j⟩
    · exact ⟨R.source_port,R.target_port⟩
    · exact ⟨R.source_port,L.patch_port clr mp i⟩
    · exact ⟨L.patch_port clr mp i,R.target_port⟩
    exact ⟨L.patch_port clr mp i,L.patch_port clr mp j⟩
  have valid : RectBit (L.ballot v m j) :=
    ⟨R.replace ports.1 ports.2 far,_,cartesian_mask v (childSide Prod.fst j),rfl⟩
  have h := work _ ⟨valid,m,j,rfl⟩
  unfold ballot at h
  split at h
  · exact h
  simpa only [compl_compl] using h.neg

#print axioms remote_child
end Room.Latch
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
