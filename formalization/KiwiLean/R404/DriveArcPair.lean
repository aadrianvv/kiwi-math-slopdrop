import KiwiLean.R404.DriveArcMark
import KiwiLean.R404.DriveArcProtect

/-! Attach an indexed family of endpoints to a physical state. The marks
share the same chart, starting corner and unqueried sites. All
auxiliary positions are recorded in the exploration label itself. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

open Boundary

structure Pair (ι : Type) (U : Set Site) where
  main : Scene U
  aux : ι → Mark main.chart
  nested : ∀ j, (aux j).width ≤ main.width

namespace Pair
variable {ι : Type} {U : Set Site} (J : Pair ι U)

def view := J.main.view
def chart : Pointed J.view.sites := J.main.chart
def mark (j : ι) : Mark J.chart := J.aux j
def marked (Q R : Quad) := J.main.marked Q R

theorem order (j : ι) : J.view.state.angle ≤ (J.mark j).angle := sub_le_sub_left (J.nested j) _
theorem sound : J.view.Sound U := J.main.sound

variable {p : Site} {G : Gap J.main.chart p} (S : Splice G)
    (dom : Domain (keep J.main.sites p)) (room : S.u < J.main.width)

def update (j : ι) (c : Bool) (C : Mark (G.next c)) : Mark (G.next c) :=
  if e : S.u < (J.aux j).width then (J.aux j).next S e c else C

theorem update_wide (j : ι) (c : Bool) (C : Mark (G.next c)) (h : S.u < (J.aux j).width) :
    J.update S j c C = (J.aux j).next S h c := dite_eq_left h

theorem update_le (j : ι) (c : Bool) (C : Mark (G.next c)) (le : C.width ≤ S.width c J.main.width) :
    (J.update S j c C).width ≤ S.width c J.main.width := by
  unfold update
  split
  · exact Mark.width_mono S (by assumption) (J.nested j) c
  exact le

def next (c : Bool) : Pair ι U :=
  let T := J.main.next S dom room c
  let C : Mark (G.next c) := ⟨T.white,T.width,T.paint⟩
  ⟨T,fun j => J.update S j c C,fun j => J.update_le S j c C le_rfl⟩

theorem kept (j : ι) {y : Site} (e : Exposed J.main.sites p y)
    (touch : J.main.chart.offset (middle p y) ≤ 2*S.r)
    (wide : 2*S.r < (J.mark j).width) (ω : Config) :
    ((J.next S dom room (ω p)).mark j).body ω = (J.mark j).body ω := by
  have avail : S.u < (J.aux j).width := S.old_left.trans_lt wide
  simp only [mark,next,update_wide J S j _ _ avail]
  exact (J.aux j).preserves S avail e (touch.trans_lt wide) ω

end Pair
#print axioms Pair.kept

end Shadow

end
end KiwiLean.R404.Triangular.Drive
