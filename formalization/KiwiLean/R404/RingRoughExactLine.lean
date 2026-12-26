import KiwiLean.R404.RingRoughExactEdges

/-! Only genuine line segments with positive integer length need
joint probabilities. An empty terminal gives no path and a one-point
terminal has vanishing price by the critical one-arm bound. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
namespace Exact
def Segment (P : Rect) :=
  (P.xlo = P.xhi ∧ P.ylo < P.yhi) ∨ (P.ylo = P.yhi ∧ P.xlo < P.xhi)

def segments : Set Signal :=
  {E | ∃ D P Q b, Proper D ∧ P.inside D ∧ Q.inside D ∧
    Segment P ∧ Segment Q ∧ Disjoint P.sites Q.sites ∧ event D P Q b = E}

variable {D P Q : Rect} {b : Bool}

theorem point_tiny (H : Probe) (off : Disjoint P.sites Q.sites)
    (flat : Flat P) (short : ¬ Segment P) : Tiny H (stretch P) (stretch Q) := by
  by_cases ok : Active P
  · have eq : P.xlo = P.xhi ∧ P.ylo = P.yhi := by
      unfold Active at ok
      unfold Flat at flat
      unfold Segment at short
      omega
    intro K
    filter_upwards [eventually_gt_atTop (K*20)] with n big
    let x : Site := (P.xlo*n,P.ylo*n)
    have mem : x ∈ (stretch P n).sites := stretch_mem (x:=(P.xlo,P.ylo)) (D:=P) ⟨le_rfl,ok.1,le_rfl,ok.2⟩ n
    refine ⟨x,20,le_rfl,?_,?_⟩
    · intro z hz _
      have same : z = x := Prod.ext (le_antisymm (hz.2.1.trans_eq (by simp only [stretch,x,eq.1])) hz.1)
        (le_antisymm (hz.2.2.2.trans_eq (by simp only [stretch,x,eq.2])) hz.2.2.1)
      simp [same,boxAround,latticeDist_self]
    intro y hy _ hit
    exact big.not_ge ((stretch_gap off (by omega) mem hy).trans hit)
  apply empty_tiny
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  exact fun ⟨_,h⟩ => ok (active_of_site np h)

theorem line_adjoin (b : Bool) (proper : Proper D) (p : P.inside D) (q : Q.inside D)
    (f : Flat P) (g : Flat Q) (off : Disjoint P.sites Q.sites) :
    Adjoin segments (openPath (stretch D) (stretch P) (stretch Q) b) := by
  have yes : Adjoin segments (event D P Q b) := by
    rw [event,← path_vote]
    by_cases small : ¬Segment P ∨ ¬Segment Q
    · apply tiny_adjoin
      exact small.imp (point_tiny _ off f) (point_tiny _ off.symm g)
    obtain ⟨left,right⟩ := not_or.mp small
    apply basic _ (vote_measurable _ _ _)
    exact ⟨D,P,Q,b,proper,p,q,not_not.mp left,not_not.mp right,off,(path_vote ..).symm⟩
  unfold event signed at yes
  split at yes
  · exact yes
  simpa only [compl_compl] using yes.neg

#print axioms line_adjoin
end Exact
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
