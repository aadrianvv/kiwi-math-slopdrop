import KiwiLean.R412.SearchStaticSourceProvenance
import KiwiLean.R412.SearchStaticTrueMatrix
import KiwiLean.R412.SearchStaticRawPort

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
attribute [local irreducible] matrixClaim bareCode program wordsRead Code.rationalRows
theorem bareCode_lp_input (bits:List Bool) (L:SourceLaws n bits) (len:bits.length=n^2) (hn:2≤n)
    (con:(sourceGraph n bits L).Connected) (p:FieldPage (JointField H h) n)
    (hp:p∈(bareCode H h n bits L len hn con).1) (imageV:PageMeta H p.1.1 p.1.2.1) (raw:List RawLine)
    (hv:p.2=some (imageV,raw)) :
    let o:=firstVertex n hn
    ∃C:Code (Fin n) H,program (H₀:=H) (flatAdj bits) o (List.finRange n) List.mem_finRange (inputOf o p.1)=some C ∧
      wordsRead raw=C.rationalRows := by
  let o:=firstVertex n hn
  let rows:=(tapeCells n bits).1
  let i:=inputOf o p.1
  let Q:RawPredicate h:=fun (m:ℕ) (rows:Cells m) (o:Fin m) (z:SerialCell h (Fin m)) (s:z.2.key.Script) (lines:List RawLine)=>
    matrixClaim (h:=h) H (edgeVal (rowEdge rows)) o ⟨serialMean o z,s⟩ lines
  have K:Q n rows o p.1.1 p.1.2.1 raw:=
    bareRaw_projection (h:=h) H Q (by
      intro a s host W
      obtain ⟨pl,e⟩:=host.1
      let : Nonempty a.z.2.key.Cells:=host.2
      exact programLabel H a s pl e W) n bits L len hn con p hp (imageV,raw) hv
  have R:matrixClaim (h:=h) H (flatAdj bits) o i raw:=
    preserveAdj (h:=h) H (edgeVal (rowEdge rows)) (flatAdj bits) o i raw (tapeCells_eq n bits) K
  unfold matrixClaim at R
  exact R
#print axioms bareCode_lp_input
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
