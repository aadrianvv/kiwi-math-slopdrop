import KiwiLean.R404.RingRoughRailPivot
import KiwiLean.R404.Dec25CorridorDiagonalLeaf
import KiwiLean.R404.Dec25CorridorElbowGeometry

/-! Each terminal slab is eventually a single Boolean pattern on
four quadrants. Its truth table does not depend on the mesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def tileRule (d : Tile) (w : Seam.Window) (v : Quadrant) : Prop :=
  axisLabel w.l w.r (grade (fun n => (d n).xlo-1)) v.1 = false ∧
  axisLabel w.l w.r (grade (fun n => (d n).xhi)) v.1 = true ∧
  axisLabel w.b w.t (grade (fun n => (d n).ylo-1)) v.2 = false ∧
  axisLabel w.b w.t (grade (fun n => (d n).yhi)) v.2 = true

def table (A : Banks) (w : Seam.Window) : Quadrant → Bool :=
  fun v => decide (∃ d ∈ A, tileRule d w v)

def piece (w : Seam.Window) (c : ℕ → Site) (t : Quadrant → Bool) (n : ℕ) :=
  {z ∈ (drawn w n).sites | t (whichSide (c n) z) = true}

def Pivots (w : Seam.Window) (p q : Tile) (c : ℕ → Site) :=
  Pivot w.l w.r p q (fun n => (c n).1) ∧ Pivot w.b w.t p q (fun n => (c n).2)

variable {A : Banks} {w : Seam.Window} {p q : Tile}

theorem pattern (canon : Canonical A) (reg : Regular A w) (simple : Simple A w)
    (a : Tip A w p) (b : Tip A w q) :
    ∃ c, Pivots w p q c ∧ slab A w =ᶠ[atTop] piece w c (table A w) := by
  obtain ⟨x,px,hx⟩ := pivot_axis canon reg a b reg.horizontal
    (fun t h => ⟨(reg.free t h).1,(reg.free t h).2.1⟩) simple.1
  obtain ⟨y,py,hy⟩ := pivot_axis canon reg a b reg.vertical
    (fun t h => (reg.free t h).2.2) simple.2
  let c (n : ℕ) : Site := (x n,y n)
  refine ⟨c,⟨px,py⟩,?_⟩
  filter_upwards [hx,hy] with n ex ey
  ext z
  rw [slab,inter_comm]
  simp only [piece,table,Set.mem_inter_iff,Set.mem_sep_iff,decide_eq_true_eq]
  refine and_congr_right fun h => ?_
  change (∃ d ∈ A, z ∈ (d n).sites) ↔ _
  refine exists_congr fun d => and_congr_right fun hd => ?_
  have X (f : Level) (m : f ∈ margins d) :=
    ex f (Finset.mem_biUnion.mpr ⟨d,hd,m⟩) z.1 h.1 h.2.1
  have Y (f : Level) (m : f ∈ margins d) :=
    ey f (Finset.mem_biUnion.mpr ⟨d,hd,m⟩) z.2 h.2.2.1 h.2.2.2
  simp only [tileRule,whichSide,c,← X (fun n => (d n).xlo-1) (by simp [margins]),
    ← X (fun n => (d n).xhi) (by simp [margins]),
    ← Y (fun n => (d n).ylo-1) (by simp [margins]),
    ← Y (fun n => (d n).yhi) (by simp [margins]),
    decide_eq_true_eq,decide_eq_false_iff_not,Rect.sites,Set.mem_ofPred_eq]
  omega

#print axioms pattern
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
