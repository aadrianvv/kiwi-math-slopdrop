import KiwiLean.R404.RingRoughRailDiagonal

/-! Physical box and elbow observations have a common description.
There are no deleted holes, moving grid tables, reference line lists
or bank representations in these observations. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
structure Terminal (w : Seam.Window) (p : Tile) : Prop where
  rated : Rated p
  live : Live p
  long : Long p
  clearX : ∀ f ∈ xends p, grade f ≠ w.l ∧ grade f ≠ w.r
  clearY : ∀ f ∈ yends p, grade f ≠ w.b ∧ grade f ≠ w.t

structure Room where
  w : Seam.Window
  c : ℕ → Site
  p : Tile
  q : Tile
  b : Bool
  pivot : Pivots w p q c
  src : Terminal w p
  dst : Terminal w q
  gap : Remote p q

def Ordinary (t : Quadrant → Bool) := cartesianPattern t ∨ ∃ v, elbowPattern t v

theorem single_ordinary (v : Quadrant) : Ordinary (singleSide v) := by
  left
  refine ⟨fun i => decide (i = v.1),fun j => decide (j = v.2),?_⟩
  rintro ⟨i,j⟩
  rcases v with ⟨k,l⟩
  simp [singleSide]

namespace Room
variable (R : Room) (t : Quadrant → Bool)

def cross := crossPiece R.w R.c t R.p R.q R.b

def vote : Signal := if R.b then R.cross t else fun n => (R.cross t n)ᶜ

theorem measurable (n : ℕ) : MeasurableSet (R.vote t n) := by
  have h : MeasurableSet (R.cross t n) := by
    simp only [cross,crossPiece,sameColour_sites]
    apply path_measurable
    intro x
    by_cases h : x ∈ piece R.w R.c t n
    · simp only [mem_ofPred_eq,mem_inter_iff,h,true_and]
      exact (measurableSet_singleton R.b).preimage (measurable_pi_apply _)
    simp [h]
  unfold vote
  split
  · exact h
  exact h.compl

theorem increasing (n : ℕ) : Monotone (fun u => u ∈ R.vote t n) := by
  intro u v le
  unfold vote
  split <;> simp only [cross,crossPiece,sameColour_sites]
  next col =>
    rintro ⟨x,hx,y,hy,path⟩
    refine ⟨x,hx,y,hy,path.mono ?_⟩
    rintro z ⟨hz,c⟩
    exact ⟨hz,le_antisymm (by rw [col]; exact Bool.le_true _) (c.symm.le.trans (le z))⟩
  next col =>
    have off := Bool.eq_false_iff.mpr col
    rintro no ⟨x,hx,y,hy,path⟩
    apply no
    refine ⟨x,hx,y,hy,path.mono ?_⟩
    rintro z ⟨hz,c⟩
    exact ⟨hz,le_antisymm ((le z).trans c.le) (by rw [off];exact Bool.false_le _)⟩

theorem reads {G : ℕ → ℝ → Config} (law : ∀ n, MeasurePreserving (G n) uniform (siteLaw critical))
    (ok : ∀ m, Ordinary m → Reads G (R.vote m)) : Reads G (R.cross t) := by
  have pass (m) (h : Ordinary m) : Reads G (R.cross m) := by
    have read := ok m h
    unfold vote at read
    split at read
    · exact read
    simpa only [compl_compl] using read.neg
  rcases rectangle_diagonal_or_elbow t with rect|diag|turn
  · exact pass t (.inl rect)
  · exact diagonal_reads law R.gap diag (fun v => pass _ (single_ordinary v))
  exact pass t (.inr turn)

#print axioms increasing
#print axioms reads
end Room
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
