import KiwiLean.R398.CardyGridError

/-!
# Error transport from vertices to every point of the closed cells

The same bound works on a shared edge: all that is needed is any
one of the closed triangles containing the evaluation point.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section


variable {V : Set Site} {D : Pointed V} {ξ K : ℝ} {w u : ℂ}
  {F : ℂ → ℂ} {P : Site → ℂ} {a x y : Site}

theorem convex_three {s t B : ℝ} {a b c : ℂ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t ≤ 1) (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B)
    (hc : ‖c‖ ≤ B) : ‖↑(1-s-t:ℝ)*a+↑s*b+↑t*c‖ ≤ B := by
  have hp : 0 ≤ 1-s-t := by linarith
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hs,abs_of_nonneg ht,abs_of_nonneg hp]
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha hp)
    (mul_le_mul_of_nonneg_left hb hs)) (mul_le_mul_of_nonneg_left hc ht)).trans_eq (by ring)

theorem Face.offset (dom : Domain V) (P : Site → ℂ) (c : ℂ) (a : Site)
    {f : Face} (inside : f.Internal V) (h : f.Closed w) :
    interp dom P w-w*c-residual P c a =
      ↑(1-f.u w-f.v w:ℝ)*(residual P c f.p-residual P c a) +
      ↑(f.u w)*(residual P c f.eastEnd-residual P c a) +
      ↑(f.v w)*(residual P c f.northEnd-residual P c a) := by
  rw [barycentric dom P inside h]
  unfold residual
  push_cast
  linear_combination -c * f.decompose w

theorem Integrates.face_error (p : Integrates V F P) (dom : Domain V)
    (q : Budget ξ (radius V)) (ctrl : InteriorControl V F ξ K) (kp : 0 ≤ K)
    (hz : w ∈ zone D ξ) (hu : InteriorMid V u) (near : dist u w ≤ 2)
    (anchor : dist w (center a) ≤ 1)
    {z : ℂ} (zy : z ∈ zone D ξ) (nz : dist z w ≤ sample ξ (radius V)) :
    ‖interp dom P z-z*F u-residual P (F u) a‖ ≤ allowance ξ K (radius V) := by
  obtain ⟨f,h⟩ := covered z
  have base : dist (center f.p) w ≤ sample ξ (radius V)+1 := by
    have le := f.close h
    rw [dist_comm] at le
    linarith only [le,dist_triangle (center f.p) z w,nz]
  have atleg {j : Site} (e : adjacent f.p j) : dist (center j) w ≤ sample ξ (radius V)+2 := by
    have tri := dist_triangle (center j) (center f.p) w
    rw [unit_distance (adjacent_symm e)] at tri
    linarith only [tri,base]
  rw [Face.offset dom P _ _ (Face.internal q zy h) h]
  exact convex_three h.1 h.2.1 h.2.2
    (p.vertex_error q ctrl kp hz hu near anchor (by linarith only [base]))
    (p.vertex_error q ctrl kp hz hu near anchor (atleg f.adj₁))
    (p.vertex_error q ctrl kp hz hu near anchor (atleg f.adj₂))

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid
