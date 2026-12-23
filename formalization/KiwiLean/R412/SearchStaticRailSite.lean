import KiwiLean.R412.SearchStaticMarkTarget
import KiwiLean.R412.SearchStaticEnteredMark
/-! Bind the actual marked point, not just its ordinal. -/
set_option autoImplicit false
set_option maxHeartbeats 45000
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Stretch.Cone.Run Stretch ForestMeter Markers Spread
attribute [local irreducible] Shape.rowSteps rowAxis markLocation enteredMark Shape.PreparedRow.rowMark
variable {h n:ℕ} (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n))
  (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
  (t:TagTable z.2.key n) (base:z.2.key.Palette) (tag:∀x,(readTagAt z.2.key t base x).1=w.tag x)
def recomputeMark (j:w.Pins) : z.2.key.Points (X:=Fin n)×ℕ :=
  enteredMark (rowAxis rows o z t base j.1) (recordedDegree rows o z w t base tag j.1) j.2
theorem recomputeMark_val (j:w.Pins) :
    (recomputeMark rows o z w t base tag j).1=w.rowMark j := by
  let f:=fun x=>(readTagAt z.2.key t base x).1
  let u:=fun e i=>markLocation rows o z f e i
  have P:(recomputeMark rows o z w t base tag j).1=u j.1 j.2.val :=
    enteredMark_read (rowAxis rows o z t base j.1) (recordedDegree rows o z w t base tag j.1) j.2
      (u j.1) (markLocation_index rows o z t base j.1)
  have Q:u j.1 j.2.val=markLocation rows o z w.tag j.1 j.2.val :=
    congrArg (fun colours=>markLocation rows o z colours j.1 j.2.val) (funext tag)
  exact P.trans (Q.trans (markLocation_target rows o z w j).symm)
theorem recomputeMark_fee (j:w.Pins) (fee:ℕ)
    (H:∀i,(rowAxis rows o z t base j.1).2+((rowAxis rows o z t base j.1).1.2.site i).2+4≤fee) :
    (recomputeMark rows o z w t base tag j).2≤fee :=
  enteredMark_fee (rowAxis rows o z t base j.1) (recordedDegree rows o z w t base tag j.1) j.2 fee H
#print axioms recomputeMark_val
#print axioms recomputeMark_fee
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
