import KiwiLean.R398.PeelMarks
import KiwiLean.R404.RingAngularOrder

/-! # Marking an arbitrary strictly separated triple of angles

The earlier choice of marks was for two Cardy windows bounded away
from the chart tip by one radian.  Here the gap may be arbitrarily
small: only the ratio of the actual boundary tile mesh to that gap
matters.  The marks are genuine hexagonal corners, in the correct
cyclic order and in the very same tiles as the ideal points. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Filter Metric Real Cardy Boundary
open KiwiLean.R404.Triangular
open scoped Topology

theorem tagged_mesh_approx {V : Set Site} (D : Pointed V) (dom : Domain V)
    {b : Triple} {r g : ℝ} (rp : 0 < r) (mesh : D.Mesh r)
    (fine : 8*r < g) (first : g ≤ b 0) (one : g ≤ b 1-b 0)
    (two : g ≤ b 2-b 1) (last : g ≤ 2*π-b 2) :
    ∃ a : Triple, Tagged D a ∧ D.Pins a b ∧ ‖a-b‖ ≤ 2*r := by
  choose a mem corner hit using fun k => D.corner_near dom (b k)
  have pins : D.Pins a b := fun k => ⟨Ioc_subset_Icc_self (mem k),hit k⟩
  obtain ⟨range,ab,bc,near⟩ := KiwiLean.R404.RingTransfer.angular_order rp fine first one two last mem
    (by intro k branch
        obtain ⟨_,x,hx,ax,bx⟩ := pins k
        have cap := mesh x hx _ ax _ bx
        rw [D.edge_dist] at cap
        have h := no_wrap (u:=8*r) (b:=a k) (a:=b k) (by positivity) branch (by linarith only [cap])
        linarith only [h])
  exact ⟨a,⟨range,corner,ab,bc⟩,pins,near⟩

#print axioms tagged_mesh_approx
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
