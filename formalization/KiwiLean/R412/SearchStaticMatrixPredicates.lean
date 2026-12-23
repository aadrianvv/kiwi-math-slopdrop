import KiwiLean.R412.SearchStaticJointMachine
import KiwiLean.R412.SearchStaticCaseProgram

/-! Every nonempty payload of the *concrete* graph-input printer supplies the
ordinal signed LP deck accepted by the tape solver, for its own original
program, without a witness or preselected row as input. Occurrence positions
are kept even when constraints repeat. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 80000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter BitWork SparseMeter
attribute [local irreducible] fixedNamePower acceptedLP physicalGate Shape.prepareRow
set_option backward.isDefEq.respectTransparency true
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
def matrixClaim (H:Diagram V E) (g:Adj (Fin n)) (o:Fin n) (i:Input h (Fin n)) (raw:List RawLine) : Prop :=
  ∃C:Code (Fin n) H, program (H₀:=H) g o (List.finRange n) List.mem_finRange i=some C ∧ wordsRead raw=C.rationalRows
def matrixCell (H:Diagram V E) (m:ℕ) (rows:Cells m) (o:Fin m) (z:SerialCell h (Fin m)) (s:z.2.key.Script) (u:PageMeta H z s×List RawLine) : Prop :=
  matrixClaim (h:=h) H (edgeVal (rowEdge rows)) o ⟨serialMean o z,s⟩ u.2
omit [Fintype V] [Fintype E] in
theorem preserveAdj (H:Diagram V E) (g g':Adj (Fin n)) (o:Fin n) (i:Input h (Fin n)) (rows:List RawLine) (eq:g=g')
    (r:matrixClaim H g o i rows) : matrixClaim H g' o i rows := eq ▸ r
#print axioms preserveAdj
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
