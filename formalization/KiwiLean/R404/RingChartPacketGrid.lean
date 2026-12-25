import KiwiLean.R404.RingDyadicGridGeometry
import KiwiLean.R404.RingColoredRimPackets
import KiwiLean.R404.RingBankEndpointTrim
/-! Honest chart conversion from coarsened fine cap to a parent cap, and
from a genuine (possibly multiply-covered) packet to the common exterior
observation window. There are no assumptions on smoothness of the rim. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Metric Real Cardy Boundary KiwiLean.R404.Triangular KiwiLean.R404.RingTransfer
theorem cap_in_dyadic_parent {V:Set Site}(D:Pointed V)(a:ℝ){h e:ℝ}(j:ℕ)
    (hp:0≤h)(tiny:3*e≤h/2):
    {x|D.tipDist (gridMark a h j) x≤h+3*e}⊆{x|D.tipDist (gridMark a (2*h) (j/2)) x≤2*h}:=by
  intro x hx
  have move:dist (direction (gridMark a h j)) (direction (gridMark a (2*h) (j/2)))≤h/2:=
    (Boundary.upper _ _).trans (grid_child_shift a h j hp)
  change dist (D.relative (center x)) (direction (gridMark a h j))≤h+3*e at hx
  change dist _ _≤2*h
  exact (dist_triangle _ (direction (gridMark a h j)) _).trans
    ((add_le_add hx move).trans (by linarith only [tiny]))
theorem actual_packet_common_cap {V:Set Site}(D:Pointed V) {b e w:ℝ} (mesh:D.Mesh e)
    {I:Set ℝ}(inside:∀t∈I,|t-b|≤w):
    rimPort D I⊆{x|D.tipDist b x≤w+e}:=by
  rintro x ⟨t,ti,y,edge,eq⟩
  have close:dist (D.relative (center x)) (direction t)≤e:=by
    rw [←D.relative_edge t,eq,D.relative_dist]
    exact mesh x edge.inside _ (center_tile _) _ (middle_tile edge.adj)
  change dist _ _≤w+e
  exact (dist_triangle _ (direction t) _).trans
    ((add_le_add close ((Boundary.upper _ _).trans (inside t ti))).trans_eq (add_comm _ _))
#print axioms cap_in_dyadic_parent
#print axioms actual_packet_common_cap
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
