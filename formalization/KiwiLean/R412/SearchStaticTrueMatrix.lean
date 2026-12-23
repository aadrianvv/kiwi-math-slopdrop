import KiwiLean.R412.SearchStaticMatrixPredicates
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 80000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter BitWork SparseMeter
attribute [local irreducible] fixedNamePower acceptedLP physicalGate Shape.prepareRow
set_option backward.isDefEq.respectTransparency true
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
attribute [local irreducible] Shape.PreparedRow.toCode program Code.rationalRows wordsRead PriceCase.put bareCode
omit [Fintype V] [Fintype E] in
theorem programLabel {k:ℕ} (H:Diagram V E) (a:PriceCase h k) (s:a.z.2.key.Script) (p:Placement H a.z.2.key)
    (placed:placementBook H a.z.2.key=some p) [Nonempty a.z.2.key.Cells]
    (W:a.z.2.key.prepareRow (edgeVal (rowEdge a.rows)) (List.finRange a.n) (clues a.o a.z.2) a.z.1.val=some a.w):
    matrixClaim (h:=h) H (edgeVal (rowEdge a.rows)) a.o ⟨serialMean a.o a.z,s⟩ a.charge.1 := by
  let i:Input h (Fin a.n):=⟨serialMean a.o a.z,s⟩
  let C:=a.w.toCode p s a.o List.mem_finRange
  have P:program (H₀:=H) (edgeVal (rowEdge a.rows)) a.o (List.finRange a.n) List.mem_finRange i=some C:=
    accepted_program_at (h:=h) (n:=a.n) (H:=H) (edgeVal (rowEdge a.rows)) a.o i p placed (has:=‹Nonempty a.z.2.key.Cells›) a.w W
  exact ⟨C,P,PriceCase.case_code_rows (H:=H) a p s⟩
#print axioms programLabel
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
