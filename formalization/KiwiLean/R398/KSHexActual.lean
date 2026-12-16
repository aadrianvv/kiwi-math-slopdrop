import KiwiLean.R398.KSHexEmbed
import KiwiLean.R398.KSHexMidpoints
import KiwiLean.R398.CardyGridCoordinates
import KiwiLean.R404.TriangularSingleContactNesting

/-!
# Exact complex embedding of the half-edge lattice

Undo the integer coordinate change in the planar lattice embedding.
At midpoints the result is precisely the physical mid-edge. At each
triangle vertex it is the barycenter of the three incident centers.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular Metric Real Cardy Boundary
open scoped Classical
noncomputable section
open SC.Grid

def decodePlane (u : Plane) : ℂ :=
  ↑((u.1-u.2)/6:ℝ) + ↑((u.1+2*u.2)/6:ℝ)*sixty

theorem plane_X (u : Plane) : X (decodePlane u) = (u.1-u.2)/6 := by
  rw [X_val,decodePlane,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  change ((u.1-u.2)/6 + (u.1+2*u.2)/6*(1/2)) - (0+(u.1+2*u.2)/6*(√3/2))/√3 = _
  field_simp
  ring

theorem plane_Y (u : Plane) : Y (decodePlane u) = (u.1+2*u.2)/6 := by
  rw [Y_val,decodePlane,Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul]
  change 2/√3 * (0+(u.1+2*u.2)/6*(√3/2)) = _
  field_simp
  ring

theorem decodePlane_injective : Function.Injective decodePlane := by
  intro u v eq
  have x := congrArg X eq
  have y := congrArg Y eq
  rw [plane_X,plane_X] at x
  rw [plane_Y,plane_Y] at y
  exact Prod.ext (by linarith only [x,y]) (by linarith only [x,y])

def actual {V : Set Site} (x : Vertex V) : ℂ := decodePlane (sitePoint (embed x))

def hub (t : Tri) : ℂ :=
  center t.1 + (if t.2 then 2/3 else 1/3)*(1+sixty)

theorem at_site (p : Site) : decodePlane (sitePoint p) =
    ↑(physicalCoords p).1 + ↑(physicalCoords p).2*sixty := rfl

theorem center_formula (p : Site) : center p = (p.1:ℂ) + (p.2:ℂ)*sixty := by
  simpa only [X_center,Y_center,Complex.ofReal_intCast] using (decode (center p)).symm

variable {V : Set Site} {x y u v : Vertex V} {e : Edge V}

theorem actual_injective (V : Set Site) : Function.Injective (actual (V := V)) :=
  decodePlane_injective.comp (sitePoint_injective.comp embed.injective)

theorem actual_triangle {t : Tri} (h : x.val = Sum.inl t) : actual x = hub t := by
  change decodePlane (sitePoint (plot x.val)) = _
  rw [h,at_site,coords_triangle,hub,center_formula]
  split <;> simp only [Complex.ofReal_add,Complex.ofReal_intCast,Complex.ofReal_div,
    Complex.ofReal_ofNat,Complex.ofReal_one] <;> ring

theorem actual_midpoint {m : Mid} (h : x.val = Sum.inr m) : actual x = point m := by
  change decodePlane (sitePoint (plot x.val)) = _
  rw [h,at_site,coords_mid,point,middle,center_formula,center_formula]
  push_cast
  ring

theorem actual_middle {m : Mid} (hm : Active V m) : actual (middleVertex hm) = point m :=
  actual_midpoint rfl

theorem actual_left (e : Edge V) : actual (left e) = hub (triAt e.val) := actual_triangle rfl
theorem actual_right (e : Edge V) : actual (right e) = point e.val.1 := actual_midpoint rfl

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
