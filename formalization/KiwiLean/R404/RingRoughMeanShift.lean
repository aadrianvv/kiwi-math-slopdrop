import KiwiLean.R404.RingRoughMeanPad

/-! An aperture in the translated rectangle moves by at most a
constant times the scale increment. In the enclosing rectangle it
is therefore covered by the enlarged aperture at the new scale. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
namespace Exact
def charge (P : Rect) (a e : ℕ) (z : Site) :=
  (P.xlo*((a:ℤ)-e)-z.1).natAbs + (P.xhi*((a:ℤ)-e)-z.1).natAbs +
  (P.ylo*((a:ℤ)-e)-z.2).natAbs + (P.yhi*((a:ℤ)-e)-z.2).natAbs

variable {a e n t r : ℕ} {z : Site} {P Q D : Rect}

theorem shift_cover (cost : charge P a e z * t ≤ r)
    {x : Site} (hx : x ∈ (stretch P (n+e*t)).sites) :
    dilate t z + x ∈ ((stretch P (n+a*t)).grow r).sites := by
  let c := charge P a e z
  have bound : (c:ℤ)*t ≤ r := by exact_mod_cast cost
  have l : P.xlo*((a:ℤ)-e)-z.1 ≤ c := by unfold c charge;omega
  have b : P.ylo*((a:ℤ)-e)-z.2 ≤ c := by unfold c charge;omega
  have h : -(c:ℤ) ≤ P.xhi*((a:ℤ)-e)-z.1 := by unfold c charge;omega
  have u : -(c:ℤ) ≤ P.yhi*((a:ℤ)-e)-z.2 := by unfold c charge;omega
  simp only [stretch,Rect.grow,Rect.sites,Set.mem_ofPred_eq,dilate,Prod.fst_add,Prod.snd_add,
    Nat.cast_add,Nat.cast_mul] at hx ⊢
  obtain ⟨v,w,p,q⟩ := hx
  exact ⟨by linarith only [v,bound,mul_le_mul_of_nonneg_right l (Int.natCast_nonneg t)],
    by linarith only [w,bound,mul_le_mul_of_nonneg_right h (Int.natCast_nonneg t)],
    by linarith only [p,bound,mul_le_mul_of_nonneg_right b (Int.natCast_nonneg t)],
    by linarith only [q,bound,mul_le_mul_of_nonneg_right u (Int.natCast_nonneg t)]⟩

def link (D P Q : Rect) (b : Bool) := openPath (stretch D) (stretch P) (stretch Q) b

theorem shift_miss (fit : Fits D a z e) (b : Bool) {m : ℕ}
    (cp : charge P a e z * t ≤ cellsAt (meshRadius (n+a*t)) (1/(m:ℝ)))
    (cq : charge Q a e z * t ≤ cellsAt (meshRadius (n+a*t)) (1/(m:ℝ))) :
    link D P Q b (n+e*t) \ (shiftConfig (-dilate t z) ⁻¹' link D P Q b (n+a*t)) ⊆
      shiftConfig (-dilate t z) ⁻¹' trouble (stretch D) (stretch P) (stretch Q) m (n+a*t) := by
  rintro ω ⟨⟨x,hx,y,hy,w⟩,no⟩
  refine ⟨b,fun h => no (h.mp ⟨_,shift_cover cp hx,_,shift_cover cq hy,w.add_left _ ?_⟩)⟩
  rintro v ⟨hv,col⟩
  exact ⟨fit.embed n t hv,by simp only [shiftConfig,Set.mem_ofPred_eq,neg_add_cancel_left];exact col⟩

#print axioms shift_miss
end Exact
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
