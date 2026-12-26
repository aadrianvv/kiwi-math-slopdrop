import KiwiLean.R404.RingRoughExactInteger

/-! Clip terminals before taking their sides. Positive integer
dilation commutes with the clip, including degenerate rectangles. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
namespace Exact
def cut (D P : Rect) : Rect :=
  ⟨max D.xlo P.xlo,min D.xhi P.xhi,max D.ylo P.ylo,min D.yhi P.yhi⟩

def Active (P : Rect) := P.xlo ≤ P.xhi ∧ P.ylo ≤ P.yhi

theorem clip_mem {D P : Rect} {z : Site} (n : ℕ) :
    z ∈ (stretch (cut D P) n).sites ↔
      z ∈ (stretch D n).sites ∧ z ∈ (stretch P n).sites := by
  simp only [stretch,cut,Rect.sites,Set.mem_ofPred_eq,
    max_mul_of_nonneg _ _ (Int.natCast_nonneg n),min_mul_of_nonneg _ _ (Int.natCast_nonneg n),
    max_le_iff,le_min_iff]
  tauto

theorem clips (D P Q : Rect) (b : Bool) : event D P Q b = event D (cut D P) (cut D Q) b := by
  have eq : openPath (stretch D) (stretch P) (stretch Q) b =
      openPath (stretch D) (stretch (cut D P)) (stretch (cut D Q)) b := by
    ext n u
    constructor
    · rintro ⟨x,hx,y,hy,w⟩
      exact ⟨x,(clip_mem n).mpr ⟨w.1.1,hx⟩,y,(clip_mem n).mpr ⟨w.target_mem.1,hy⟩,w⟩
    rintro ⟨x,hx,y,hy,w⟩
    exact ⟨x,((clip_mem n).mp hx).2,y,((clip_mem n).mp hy).2,w⟩
  rw [event,event,eq]

theorem cut_inside (D P : Rect) : (cut D P).inside D :=
  ⟨le_max_left ..,min_le_left ..,le_max_left ..,min_le_left ..⟩

theorem cuts_off {P Q : Rect} (D : Rect) (off : Disjoint P.sites Q.sites) :
    Disjoint (cut D P).sites (cut D Q).sites :=
  off.mono (Rect.inside_sub ⟨le_max_right ..,min_le_right ..,le_max_right ..,min_le_right ..⟩)
    (Rect.inside_sub ⟨le_max_right ..,min_le_right ..,le_max_right ..,min_le_right ..⟩)

theorem active_of_site {P : Rect} {n : ℕ} (np : 0 < n) {x : Site}
    (h : x ∈ (stretch P n).sites) : Active P := by
  have pos : 0 < (n:ℤ) := by exact_mod_cast np
  exact ⟨(mul_le_mul_iff_left₀ pos).mp (h.1.trans h.2.1),
    (mul_le_mul_iff_left₀ pos).mp (h.2.2.1.trans h.2.2.2)⟩

#print axioms clips
#print axioms cuts_off
end Exact
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
