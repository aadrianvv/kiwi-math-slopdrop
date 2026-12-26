import KiwiLean.R404.RingRoughPaintScales

/-! Distinct gate terminals have a gap that diverges in lattice
units. This uses the actual gate half-width 2r and compares each
of the three types of row query separately. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {l r h s t K : ℕ} {x y : Site}

theorem gate_span {i : Fin (8*l)} (hx : x ∈ gate r (rowPoint l r i)) :
    l*r ≤ latticeDist 0 x + 2*r ∧ latticeDist 0 x ≤ l*r + 2*r := by
  have eq := row_dist (row_mem.mpr ⟨i,rfl⟩ : rowPoint l r i ∈ Corridor.row l r)
  constructor
  · rw [← eq]
    exact (latticeDist_triangle _ x _).trans
      (Nat.add_le_add_left ((latticeDist_comm _ _).trans_le hx) _)
  rw [← eq]
  exact (latticeDist_triangle _ _ _).trans (Nat.add_le_add_left hx _)

theorem row_distinct (scale : Scales l r h s t) (big : 8 ≤ l) (wide : 4*r ≤ h)
    (fine : K < r) (idx : GateIndex l) (hx : x ∈ firstBank r idx)
    (hy : y ∈ nextBank r s t idx) (close : latticeDist x y ≤ K) : False := by
  have u := (latticeDist_triangle 0 x y).trans (Nat.add_le_add_left close _)
  have v := (latticeDist_triangle 0 y x).trans
    (Nat.add_le_add_left ((latticeDist_comm _ _).trans_le close) _)
  rcases idx with ⟨_,i | j | ⟨i,j⟩⟩
  · have := (gate_span (i:=i) hx).1
    change latticeDist 0 y = s+1 at hy
    have := scale.low
    omega
  · have := (gate_span (i:=j) hx).2
    change latticeDist 0 y = t at hy
    have := scale.high
    omega
  have a := (gate_span (i:=i) hx).2
  have b := (gate_span (i:=j) hy).1
  rw [mul_assoc] at b
  have := Nat.mul_le_mul_right r big
  omega

#print axioms row_distinct
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
