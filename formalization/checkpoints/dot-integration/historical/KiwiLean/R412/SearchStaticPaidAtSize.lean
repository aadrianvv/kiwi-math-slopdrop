import KiwiLean.R412.SearchStaticScalarCharges
import KiwiLean.R412.SearchStaticMeasuredLP
section
/-! An actual total per-record rendering algorithm. Failed candidates emit
no LP; successful ones construct the row from physical tag scans, then use
the entire signed-word writer. Only fixed-host advice is nonuniform. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 65000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter SparseMeter BitWork
variable {h n:ℕ} {V E:Type}
attribute [local irreducible] acceptedLP readNameCounts useWidth
variable (k:ℕ) (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n))
  (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
  (t:TagTable z.2.key n) (b:z.2.key.Palette) (tag:∀ x,(readTagAt z.2.key t b x).1=w.tag x)
  (C:w.GroundCaps (readNameCounts rows o z w t b tag) ((n+2)^k)) (hits:List (SerialHit h (Fin n)))
attribute [local irreducible] measuredLP widthMeter
variable (gg tt:ℕ) (out:Option (List RawLine)×ℕ)
theorem payMeasuredOn (eq:let x:=measuredLP k rows o z w t b tag C hits;out=(some x.1,gg+tt+x.2+8)):
    let x:=acceptedLP rows o z w t b tag ((n+2)^k) C hits
    out=(some x.1,gg+tt+((widthMeter n k).2+x.2+3)+8) :=
  @payBoth (List RawLine) gg tt (widthMeter n k).2 (measuredLP k rows o z w t b tag C hits)
    (acceptedLP rows o z w t b tag ((n+2)^k) C hits) out eq (measuredLP_price k rows o z w t b tag C hits)
#print axioms payMeasuredOn
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
