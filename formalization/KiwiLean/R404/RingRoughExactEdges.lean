import KiwiLean.R404.RingRoughExactSeparate

/-! A path from one clipped rectangle to a disjoint second one
can start on one of the four sides and end on one of the other
four. This also covers a terminal reduced to a segment or a point. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
namespace Exact
abbrev Face := Bool × Bool

def edge (P : Rect) : Face → Rect
  | (false,false) => {P with xhi := P.xlo}
  | (false,true) => {P with xlo := P.xhi}
  | (true,false) => {P with yhi := P.ylo}
  | (true,true) => {P with ylo := P.yhi}

def Flat (P : Rect) := P.xlo = P.xhi ∨ P.ylo = P.yhi

variable {P Q D : Rect} {n : ℕ}

theorem edge_flat (P : Rect) (i : Face) : Flat (edge P i) := by
  rcases i with ⟨_ | _,_ | _⟩ <;> simp [Flat,edge]

theorem edge_inside (h : Active P) (i : Face) : (edge P i).inside P := by
  rcases i with ⟨_ | _,_ | _⟩ <;> simp [Rect.inside,edge,h.1,h.2]

theorem inside_stretch (h : P.inside D) (n : ℕ) :
    (stretch P n).sites ⊆ (stretch D n).sites :=
  Rect.inside_sub ⟨mul_le_mul_of_nonneg_right h.1 (Int.natCast_nonneg n),
    mul_le_mul_of_nonneg_right h.2.1 (Int.natCast_nonneg n),
    mul_le_mul_of_nonneg_right h.2.2.1 (Int.natCast_nonneg n),
    mul_le_mul_of_nonneg_right h.2.2.2 (Int.natCast_nonneg n)⟩

theorem on_edge {x y : Site} (hx : x ∈ (stretch P n).sites) (hy : y ∉ (stretch P n).sites)
    (adj : adjacent x y) : ∃ i, x ∈ (stretch (edge P i) n).sites := by
  have sm := adjacent_latticeDist_le_one adj
  simp only [stretch,Rect.sites,Set.mem_ofPred_eq,latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub] at hx hy sm
  by_cases a : x.1 = P.xlo*n
  · exact ⟨(false,false),hx.1,a.le,hx.2.2⟩
  by_cases b : x.1 = P.xhi*n
  · exact ⟨(false,true),b.ge,hx.2⟩
  by_cases c : x.2 = P.ylo*n
  · exact ⟨(true,false),hx.1,hx.2.1,hx.2.2.1,c.le⟩
  exact ⟨(true,true),hx.1,hx.2.1,show P.yhi*n ≤ x.2 by omega,hx.2.2.2⟩

theorem until_edge {U : Set Site} {x y : Site} (w : Walk U x y)
    (hx : x ∈ (stretch P n).sites) (hy : y ∉ (stretch P n).sites) :
    ∃ i, ∃ z ∈ (stretch (edge P i) n).sites, Walk U z y := by
  rcases w.stay_or_first_exit hx with stay|⟨z,t,h,adj,_,out⟩
  · exact (hy stay.target_mem.2).elim
  obtain ⟨i,hi⟩ := on_edge h.target_mem.2 out adj
  exact ⟨i,z,hi,(h.mono fun _ hz => hz.1).symm.trans w⟩

#print axioms until_edge
end Exact
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
