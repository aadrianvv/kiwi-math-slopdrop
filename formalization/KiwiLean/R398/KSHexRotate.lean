import KiwiLean.R398.KSHexTile

/-!
# The physical orientation of the three half-edges

For both elementary triangles the order horizontal, diagonal,
vertical is counterclockwise. Moving to the next half-edge
multiplies the initial displacement by the same cube root of unity.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular Metric Real Cardy Boundary
open scoped Classical
noncomputable section

theorem point_rotate (t : Tri) (i : Fin 3) :
    point (sideAt t (ccw (i+1))) - hub t =
      SC.τ * (point (sideAt t (ccw i)) - hub t) := by
  have a : center east = 1 := SC.Grid.east_center
  have b : center north = sixty := SC.Grid.north_center
  have poly : sixty^2 - sixty + 1 = 0 := by
    have e := SC.tau_quad
    rw [tau_eq_sixty_sub_one] at e
    linear_combination e
  obtain ⟨p,h⟩ := t
  cases h <;> fin_cases i <;>
    norm_num [ccw,point,sideAt,sideShift,face₀,face₁,middle,hub,
      SC.Grid.center_add,a,b,tau_eq_sixty_sub_one]
  · linear_combination poly/3
  · linear_combination -poly/6
  · linear_combination -poly/6
  · linear_combination -poly/3
  · linear_combination poly/6
  · linear_combination poly/6

variable {V : Set Site} {t : Tri} (h : ∀ i, Active V (sideAt t i))

theorem actual_center :
    actual (left (half (h 0) t.2)) = hub t :=
  actual_triangle (congrArg Sum.inl (triAt_sideAt t 0))

theorem actual_rotate (i : Fin 3) :
    actual (middleVertex (h (ccw (i+1)))) - actual (left (half (h 0) t.2)) =
      SC.τ * (actual (middleVertex (h (ccw i))) - actual (left (half (h 0) t.2))) := by
  rw [actual_middle,actual_middle,actual_center,point_rotate]

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
