import KiwiLean.R404.Dec26HoneycombContinuousComparator
import KiwiLean.R404.Dec26OrdinaryBoundaryClock

/-! The actual honeycomb comparator traverses its four true arcs as one
continuous loop with matched parameter endpoints. It never uses an
unoriented nearest-point rule in place of a parametrized competitor. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.RectRim
open Set unitInterval KiwiLean.R404.OrdinaryPolygon
open scoped unitInterval

def corner (D : Rect) : Side → ℝ × ℝ
  | .south => (D.xlo,D.ylo) | .east => (D.xhi,D.ylo)
  | .north => (D.xhi,D.yhi) | .west => (D.xlo,D.yhi)

theorem clock_zero (D : Rect) (s : Side) : clockPoint D s 0 = corner D s := by
  cases s <;> simp [clockPoint,corner]
theorem clock_finish (D : Rect) (s : Side) (w : D.xlo≤D.xhi) (h : D.ylo≤D.yhi) :
    clockPoint D s (length D s) = corner D s.next := by
  have pm : ((length D s:ℤ):ℝ) ≠ 0 := by
    obtain ⟨hp,hm⟩ := steps_pos D s w h
    rw [←hm]; exact_mod_cast hp.ne'
  have reduce : (length D s:ℝ)*(sideSpan D s:ℝ)/(length D s:ℝ)=(sideSpan D s:ℝ) := by
    field_simp
  unfold clockPoint
  dsimp only
  rw [reduce]
  cases s <;> simp [corner,Side.next,sideSpan]

def zigPath (R : ℝ) (rp : 0<R) (D : Rect) (s : Side) (w : D.xlo≤D.xhi) (h : D.ylo≤D.yhi) :
    Path (physical R (dualAxial (knot D s 0))) (physical R (dualAxial (knot D s.next 0))) where
  toFun := physical R ∘ zig D s
  continuous_toFun := (side_comparator R rp D s w h).1
  source' := by simp only [Function.comp_apply,zig,polygon_start,Nat.cast_zero]
  target' := by simp only [Function.comp_apply,zig,polygon_end,(steps_pos D s w h).2,turns]

def straightPath (R : ℝ) (rp : 0<R) (D : Rect) (s : Side) (w : D.xlo≤D.xhi) (h : D.ylo≤D.yhi) :
    Path (physical R (corner D s)) (physical R (corner D s.next)) where
  toFun := physical R ∘ straight D s
  continuous_toFun := (side_comparator R rp D s w h).2.1
  source' := by simp only [Function.comp_apply,straight,polygon_start,Nat.cast_zero,clock_zero]
  target' := by simp only [Function.comp_apply,straight,polygon_end,(steps_pos D s w h).2,clock_finish D s w h]

theorem closed_reference_within (R : ℝ) (rp : 0<R) (D : Rect) (w : D.xlo≤D.xhi) (h : D.ylo≤D.yhi) :
    let Z := fun s => zigPath R rp D s w h
    let P := fun s => straightPath R rp D s w h
    ∀ t : I, dist (four_walls (Z .south) (Z .east) (Z .north) (Z .west) t)
      (four_walls (P .south) (P .east) (P .north) (P .west) t) ≤ 3/R := by
  apply four_walls_close <;> exact (side_comparator R rp D _ w h).2.2

#print axioms closed_reference_within
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.RectRim
end



