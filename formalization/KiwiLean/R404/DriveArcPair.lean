import KiwiLean.R404.DriveArcMark
import KiwiLean.R404.DriveArcProtect

/-! Attach another endpoint to a physical state. The marks
share the same chart, starting corner and unqueried sites. The
auxiliary position is recorded in the exploration label itself. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

open Boundary

structure Pair (U : Set Site) where
  main : Scene U
  aux : Mark main.chart
  nested : aux.width ≤ main.width

namespace Pair
variable {U : Set Site} (J : Pair U)

def view := J.main.view
def chart : Pointed J.view.sites := J.main.chart
def mark : Mark J.chart := J.aux
def marked (Q R : Quad) := J.main.marked Q R

theorem order : J.view.state.angle ≤ J.mark.angle := sub_le_sub_left J.nested _
theorem sound : J.view.Sound U := J.main.sound

variable {p : Site} {G : Gap J.main.chart p} (S : Splice G)
    (dom : Domain (keep J.main.sites p)) (room : S.u < J.main.width)

def update (c : Bool) (C : Mark (G.next c)) : Mark (G.next c) :=
  if e : S.u < J.aux.width then J.aux.next S e c else C

theorem update_wide (c : Bool) (C : Mark (G.next c)) (h : S.u < J.aux.width) :
    J.update S c C = J.aux.next S h c := dite_eq_left h

theorem update_le (c : Bool) (C : Mark (G.next c)) (le : C.width ≤ S.width c J.main.width) :
    (J.update S c C).width ≤ S.width c J.main.width := by
  unfold update
  split
  · exact Mark.width_mono S (by assumption) J.nested c
  exact le

def next (c : Bool) : Pair U :=
  let T := J.main.next S dom room c
  let C : Mark (G.next c) := ⟨T.white,T.width,T.paint⟩
  ⟨T,J.update S c C,J.update_le S c C le_rfl⟩

theorem kept {y : Site} (e : Exposed J.main.sites p y)
    (touch : J.main.chart.offset (middle p y) ≤ 2*S.r)
    (wide : 2*S.r < J.mark.width) (ω : Config) :
    (J.next S dom room (ω p)).mark.body ω = J.mark.body ω := by
  have avail : S.u < J.aux.width := S.old_left.trans_lt wide
  simp only [mark,next,update_wide J S _ _ avail]
  exact J.aux.preserves S avail e (touch.trans_lt wide) ω

end Pair
#print axioms Pair.kept

end Shadow

end
end KiwiLean.R404.Triangular.Drive
