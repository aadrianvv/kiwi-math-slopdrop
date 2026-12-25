import KiwiLean.R404.RingBankGap
/-! # Common separation for either pair of opposite closed angular arcs -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Metric Real Cardy Boundary KiwiLean.R404.Triangular
theorem separated_lifts {g l₀ l₁ r₀ r₁ x y : ℝ} (gp : 0<g)
    (m : g≤r₀-l₁) (o : g≤2*π+l₀-r₁) (hx : x∈Icc l₀ l₁) (hy : y∈Icc r₀ r₁) :
    g/8≤dist (direction x) (direction y) := by
  apply chord_gap gp
  · rw [abs_of_nonpos (by linarith only [hx.2,hy.1,m,gp] : x-y≤0)]
    linarith only [hx.2,hy.1,m]
  rw [abs_of_nonpos (by linarith only [hx.2,hy.1,m,gp] : x-y≤0)]
  linarith only [hx.1,hy.2,o]
theorem touched_opposite_far {V : Set Site} (D : Pointed V) {e d s t : ℝ}
    (mesh:D.Mesh e) {x:Site} (vx:x∈V) (touch:D.edge s∈tile x)
    (apart:d≤dist (direction s) (direction t)) : d-e≤D.tipDist t x := by
  have near : dist (D.relative (center x)) (direction s) ≤ e := by
    rw [← D.relative_edge s,D.relative_dist]
    exact mesh x vx _ (center_tile _) _ touch
  have tri := dist_triangle (direction s) (D.relative (center x)) (direction t)
  rw [dist_comm (direction s) (D.relative (center x))] at tri
  exact sub_le_iff_le_add'.mpr <| apart.trans (tri.trans (add_le_add near le_rfl))
#print axioms touched_opposite_far
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
