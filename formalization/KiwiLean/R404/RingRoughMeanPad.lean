import KiwiLean.R404.RingRoughMeanTauber

/-! An integer rectangle may be arbitrarily far from the origin.
A common larger translated dilate contains both the n and n+t
rectangles. The translation used for both comparisons is identical. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
namespace Exact

def Fits (D : Rect) (a : ℕ) (z : Site) (e : ℕ) :=
  D.xlo*((a:ℤ)-e) ≤ z.1 ∧ z.1 ≤ D.xhi*((a:ℤ)-e) ∧
  D.ylo*((a:ℤ)-e) ≤ z.2 ∧ z.2 ≤ D.yhi*((a:ℤ)-e)

theorem fits_axis {u v : ℤ} (lt : u < v) {m : ℕ} (a : u.natAbs ≤ m) (b : v.natAbs ≤ m)
    {e : ℕ} (small : e ≤ 1) :
    u*((↑(2*m:ℕ):ℤ)-e) ≤ (u+v)*m ∧ (u+v)*m ≤ v*((↑(2*m:ℕ):ℤ)-e) := by
  have pos := mul_le_mul_of_nonneg_right (show u+1 ≤ v by omega) (Int.natCast_nonneg m)
  interval_cases e <;> push_cast <;> constructor <;> nlinarith [show -(m:ℤ) ≤ u by omega,
    show v ≤ (m:ℤ) by omega]

theorem fits {D : Rect} (h : Proper D) : ∃ a : ℕ, 1 ≤ a ∧ ∃ z, ∀ e ≤ 1, Fits D a z e := by
  let m := D.xlo.natAbs + D.xhi.natAbs + D.ylo.natAbs + D.yhi.natAbs + 1
  refine ⟨2*m,by unfold m;omega,((D.xlo+D.xhi)*m,(D.ylo+D.yhi)*m),?_⟩
  intro e small
  have x := fits_axis h.1 (m:=m) (by unfold m;omega) (by unfold m;omega) small
  exact ⟨x.1,x.2,fits_axis h.2 (by unfold m;omega) (by unfold m;omega) small⟩

def dilate (t : ℕ) (z : Site) : Site := (z.1*t,z.2*t)

theorem Fits.embed {D : Rect} {a e : ℕ} {z : Site} (h : Fits D a z e)
    (n t : ℕ) {x : Site} (hx : x ∈ (stretch D (n+e*t)).sites) :
    dilate t z + x ∈ (stretch D (n+a*t)).sites := by
  obtain ⟨l,r,b,u⟩ := h
  simp only [stretch,Rect.sites,Set.mem_ofPred_eq,dilate,Prod.fst_add,Prod.snd_add,
    Nat.cast_add,Nat.cast_mul] at hx ⊢
  obtain ⟨v,w,p,q⟩ := hx
  exact ⟨by linarith only [v,mul_le_mul_of_nonneg_right l (Int.natCast_nonneg t)],
    by linarith only [w,mul_le_mul_of_nonneg_right r (Int.natCast_nonneg t)],
    by linarith only [p,mul_le_mul_of_nonneg_right b (Int.natCast_nonneg t)],
    by linarith only [q,mul_le_mul_of_nonneg_right u (Int.natCast_nonneg t)]⟩

#print axioms fits
#print axioms Fits.embed
end Exact
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
