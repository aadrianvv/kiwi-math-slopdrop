import KiwiLean.R404.QuadSelection
import KiwiLean.R404.QuadRunFloor
import KiwiLean.R404.QuadIncident

/-! Exact compatibility of the centered rhombus with the
integer segment events at every even dilation. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Prefix
open KiwiLean.R404.Triangular.QuadLimit

open KiwiLean.R398.Arm.Transform.Stop Cardy
open KiwiLean.R404.Triangular.QuadLimit.Square

def slope (k : ℕ) (i : ℤ) := 2*(i:ℝ)/k

def pairEvent (k : ℕ) (i j : ℤ) (n : ℕ) :=
  crossing n (floorStart true n) (floorStop true (slope k i) n)
    (floorStart false n) (floorStop false (slope k j) n)

theorem even_price {k : ℕ} (kp : 0 < k) (i j : ℤ) (m : ℕ) :
    mass (observe k 0 k i j (2*m)) = mass (pairEvent k i j (k*m)) := by
  let c : Site := (3*((k*m:ℕ):ℤ),((k*m:ℕ):ℤ))
  let T : Quad := ⟨Square.sites (k*m),Square.domain _,Square.shore true (k*m) (floorStart true (k*m))
    (floorStop true (slope k i) (k*m)),Square.shore false (k*m) (floorStart false (k*m))
    (floorStop false (slope k j) (k*m)),0⟩
  suffices inc : Incident (box k 0 k) (west k 0 i) (east k 0 j) (2*m) c T from inc.price
  have last (a : ℤ) : ⌊slope k a*((k*m:ℕ):ℝ)⌋ = 2*(a*(m:ℤ)) := by
    unfold slope
    rw [multiple kp]
    ring
  refine ⟨fun x => ?_,fun x _ => ?_,fun x _ => ?_⟩
  all_goals
    simp only [T,Square.member,abs_le,box,west,east,stretch,Rect.sites,Set.mem_ofPred_eq,
      c,Prod.fst_add,Prod.snd_add,Square.shore,floorStart,floorStop,Square.innerX,Square.rise,Bool.false_eq_true,
      ite_true,ite_false,last]
    push_cast
    ring_nf
    omega

#print axioms even_price

end Banks.Exact.Prefix
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
