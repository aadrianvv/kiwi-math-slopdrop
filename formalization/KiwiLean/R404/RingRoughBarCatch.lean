import KiwiLean.R404.RingRoughBarChannel
import KiwiLean.R404.RingRoughBarCenters

/-! All long paths in one configuration from a terminal
rectangle hit at least one of its vertical probes, outside the
same union of rare tall-crossing events. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Bar

variable {m n K : ℕ} {P Q : Rect} {b : Bool}

def bad (P : Rect) (m n : ℕ) (b : Bool) :=
  ⋃ z ∈ centers P, fault (z.1*n) (z.2*n) m n b

theorem intercept {ω : Config} {x y : Site} {U : Set Site} (mp : 0 < m) (np : 0 < n)
    (w : Walk U x y) (same : U ⊆ {z | ω z = b}) (hx : x ∈ (stretch P n).sites)
    (far : reach m*n < latticeDist x y) (ok : ω ∉ bad P m n b) :
    ∃ z ∈ centers P, ∃ t ∈ (stretch (rod m z) n).sites, Walk U x t := by
  obtain ⟨z,hz,lo,hi,d,u,successor⟩ := cell np hx
  rcases lo.eq_or_lt with l|l
  · exact ⟨z,hz,x,on_rod (m:=m) (z:=z) l.symm (by omega) (by omega),Walk.refl w.1⟩
  have clear : ω ∉ fault (z.1*n) (z.2*n) m n b :=
    fun e => ok (mem_iUnion₂.mpr ⟨z,hz,e⟩)
  obtain ⟨t,p,e,a,c⟩ := channel mp np w same l hi d u far clear
  rcases e with i|i
  · exact ⟨z,hz,t,on_rod (z:=z) i a c,p⟩
  exact ⟨_,successor l,t,on_rod (z:=z) (s:=z.1+1) (by rwa [add_one_mul]) a c,p⟩

theorem bad_price (P : Rect) (m : ℕ) (np : 0 < n) (b : Bool) :
    mass (bad P m n b) ≤ (centers P).card * (2*(1/2:ℝ)^m) := by
  unfold bad mass
  apply (measureReal_biUnion_finset_le ..).trans
  simpa only [mass,Finset.sum_const,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=centers P) (fun z _ => price (z.1*n) (z.2*n) np m b)

#print axioms intercept
#print axioms bad_price

end Banks.Exact.Bar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
