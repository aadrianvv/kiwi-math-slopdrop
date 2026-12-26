import KiwiLean.R404.Dec26HoneycombWallClock
import Mathlib.Analysis.Convex.Combination

/-! Synchronised piecewise-linear interpolation between the actual ordered
rim vertices and the Euclidean edges. The bound is uniform even at the
zig-zag corners or when one side has few sites. Thus this is a genuine
parametrized estimate, rather than a setwise Hausdorff comparison. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.RectRim
open Set
open scoped Classical

def mix (t:ℝ)(a b:ℝ×ℝ):ℝ×ℝ:=((1-t)*a.1+t*b.1,(1-t)*a.2+t*b.2)

private theorem affine_bound {x X y Y t C:ℝ}(p:0≤t)(q:t≤1)
    (a:|x-X|≤C)(b:|y-Y|≤C):
    |((1-t)*x+t*y)-((1-t)*X+t*Y)|≤C:=by
  obtain ⟨al,au⟩:=abs_le.mp a
  obtain ⟨bl,bu⟩:=abs_le.mp b
  apply abs_le.mpr
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr al),
      mul_nonneg p (sub_nonneg.mpr bl)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr au),
      mul_nonneg p (sub_nonneg.mpr bu)]

theorem interpolated_coordinates (D:Rect)(s:Side)(n:ℤ)(w:D.xlo≤D.xhi)(h:D.ylo≤D.yhi)
    (nn:0≤n)(last:n<length D s)(t:ℝ)(pt:0≤t)(tb:t≤1):
    let z:=mix t (dualAxial (knot D s n)) (dualAxial (knot D s (n+1)))
    let p:=mix t (clockPoint D s n) (clockPoint D s (n+1))
    |z.1-p.1|≤2 ∧ |z.2-p.2|≤2:=by
  obtain ⟨x,y⟩:=clock_bounds D s n w h nn last.le
  obtain ⟨X,Y⟩:=clock_bounds D s (n+1) w h (by omega) (by omega)
  exact ⟨affine_bound pt tb x X,affine_bound pt tb y Y⟩

/-- After passing to physical coordinates in the actual equilateral
lattice, the Cartesian sup bound is at most three mesh units. -/
theorem interpolated_cartesian (D:Rect)(s:Side)(n:ℤ)(w:D.xlo≤D.xhi)(h:D.ylo≤D.yhi)
    (nn:0≤n)(last:n<length D s)(t:ℝ)(pt:0≤t)(tb:t≤1)(R:ℝ)(rp:0<R):
    let z:=mix t (dualAxial (knot D s n)) (dualAxial (knot D s (n+1)))
    let p:=mix t (clockPoint D s n) (clockPoint D s (n+1))
    |(z.1+z.2/2)/R-(p.1+p.2/2)/R|≤3/R ∧
    |(Real.sqrt 3*z.2/2)/R-(Real.sqrt 3*p.2/2)/R|≤3/R:=by
  intro z p
  obtain ⟨x,y⟩:=interpolated_coordinates D s n w h nn last t pt tb
  change |z.1-p.1|≤2 at x
  change |z.2-p.2|≤2 at y
  obtain ⟨xl,xh⟩:=abs_le.mp x
  obtain ⟨yl,yh⟩:=abs_le.mp y
  have pos:=Real.sqrt_nonneg (3:ℝ)
  have bd:Real.sqrt 3≤2:=by nlinarith only [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)]
  constructor <;> rw [←sub_div,abs_div,abs_of_pos rp] <;> apply div_le_div_of_nonneg_right _ rp.le <;> apply abs_le.mpr
  · constructor <;> linarith only [xl,xh,yl,yh]
  · constructor <;> nlinarith only [mul_nonneg pos (sub_nonneg.mpr yl),
      mul_nonneg pos (sub_nonneg.mpr yh),bd]

#print axioms interpolated_coordinates
#print axioms interpolated_cartesian
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.RectRim
end
