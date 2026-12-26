import KiwiLean.R404.DriveArcReveal
import KiwiLean.R404.DriveArcBinding

/-! Realize all auxiliary endpoints on every physical position
with the same deterministic mesh estimate and angular clearances. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

namespace Pair
variable {ι : Type} {U : Set Site} {A β L : ℝ} (charts : DomainCharts)
    (le : tileConstant ≤ A) (weak : β ≤ holder) (top : 1 ≤ L)
    (small : ∀ m : ℝ, L ≤ m → Boundary.Small (A*m^(-β)) (1/100))

include charts le weak top small in
theorem update_exists (J : Pair ι U) (Q R : Quad) (mark : J.marked Q R)
    (near : PairNear Q R (1/8)) (large : L ≤ radius J.view.sites)
    (gap : 32*localError A β J.view.sites ≤ 2*π-J.view.state.angle) :
    ∃ t : PhysicalStep view chart marked J Q R, J.updates t (localError A β J.view.sites) := by
  change 32*localError A β J.main.sites ≤ 2*π-(2*π-J.main.width) at gap
  rw [sub_sub_cancel] at gap
  exact J.reveal charts (J.main.chart_mesh le weak (top.trans large))
    (mul_pos (tileConstant_pos.trans_le le) (rpow_pos_of_pos J.main.chart.toDiskMap.pos _))
    (small _ large) gap mark near

def physical (J : Pair ι U) (sites : J.view.sites = U) (exterior : J.view.white = Uᶜ)
    (starts : J.view.state = initial) : Physical U A β L where
  pos := Pair ι U
  view := view
  maps := chart
  first := J
  sites := sites
  exterior := exterior
  starts := starts
  sound := sound
  domains K := K.main.dom
  arc K := K.main.paint.arc
  marked := marked
  marks K _ _ := K.main.marks
  select K large _ := K.main.select (K.main.chart_mesh le weak (top.trans large))
    (mul_pos (tileConstant_pos.trans_le le) (rpow_pos_of_pos K.main.chart.toDiskMap.pos _))
    ((small _ large).le.trans (small _ large).tiny)
  reveal K Q R m n h g := (update_exists charts le weak top small K Q R m n h g).nonempty

theorem binds (J : Pair ι U) (sites : J.view.sites = U) (exterior : J.view.white = Uᶜ)
    (starts : J.view.state = initial) :
    Binds (physical charts le weak top small J sites exterior starts) mark :=
  update_exists charts le weak top small

end Pair
#print axioms Pair.binds

end Shadow

end
end KiwiLean.R404.Triangular.Drive
