import KiwiLean.R412.SearchStaticCaseProgram
import KiwiLean.R412.SearchStaticWords
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run
open scoped Classical
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    {z:SerialCell h (Fin n)} {s:z.2.key.Script}
attribute [local irreducible] Shape.PreparedRow.toCode program fixedNamePower acceptedLP Shape.prepareRow
set_option backward.isDefEq.respectTransparency true
omit [Fintype V] [Fintype E] in
theorem PriceCase.lawProgram {k:ℕ} (a:PriceCase h k)(sc:a.z.2.key.Script)(p:Placement H a.z.2.key)
    (hp:placementBook H a.z.2.key=some p)[has:Nonempty a.z.2.key.Cells]
    (W:a.z.2.key.prepareRow (edgeVal (rowEdge a.rows)) (List.finRange a.n) (clues a.o a.z.2) a.z.1.val=some a.w):
    program (H₀:=H) (edgeVal (rowEdge a.rows)) a.o (List.finRange a.n) List.mem_finRange (inputOf a.o ⟨a.z,sc,0⟩)=
      some (a.w.toCode p sc a.o List.mem_finRange):=by
  let i:Input h (Fin a.n):=⟨serialMean a.o a.z,sc⟩
  have pr:=accepted_program_at (h:=h) (n:=a.n) (H:=H) (edgeVal (rowEdge a.rows)) a.o i p hp (has:=has) a.w W
  exact pr
#print axioms PriceCase.lawProgram
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
