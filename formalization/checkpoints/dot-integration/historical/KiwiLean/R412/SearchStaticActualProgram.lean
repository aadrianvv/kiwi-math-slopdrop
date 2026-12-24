import KiwiLean.R412.SearchStaticRecordState
import KiwiLean.R412.SearchStaticRecordHit
import KiwiLean.R412.SearchStaticProgramView
/-! ## SearchStaticEmitCorrect -/
section
/-! Observe the actual emitted Code through a homogeneous rational matrix,
so that even rows with very different dependent alphabets can be compared.
The check makes no feasibility assumption on any accepted code. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 65000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter StaticMeter BitWork
variable {h n:ℕ} {V E X:Type} {H:Diagram V E}
namespace StaticMeter
attribute [local irreducible] Shape.PreparedRow.listing Shape.PreparedRow.printedMatrix Code.rationalRows acceptedLP cooked emitRecord program
theorem emit_matrix_exact (H:Diagram V E) (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (scr:z.2.key.Script)
    (hr:rows.length≤n^2) (hz:z∈(storedSerial h (List.finRange n)).1) (G:SimpleGraph (Fin n))
    (g:Represents (edgeVal (rowEdge rows)) G) (hg:G.Connected) (hn:2≤n)
    (hits:List (SerialHit h (Fin n))) (F:hits=rowExpected (edgeVal (rowEdge rows)) (List.finRange n) o z) :
    (emitRecord H rows o z scr hr hz G g hits).1.map wordsRead=
      (program (H₀:=H) (edgeVal (rowEdge rows)) o (List.finRange n) List.mem_finRange ⟨serialMean o z,scr⟩).map Code.rationalRows := by
  let i:Input h (Fin n):=⟨serialMean o z,scr⟩
  let q:=emitRecord H rows o z scr hr hz G g hits
  have E:=emitted_state H rows o z scr hr hz G g hits
  change q.1.map wordsRead=(program (H₀:=H) (edgeVal (rowEdge rows)) o (List.finRange n) List.mem_finRange i).map Code.rationalRows
  cases P:program (H₀:=H) (edgeVal (rowEdge rows)) o (List.finRange n) List.mem_finRange i with
  | none=>
    rw [show q.1=none from absent_of_false q.1 (E.trans (congrArg Option.isSome P))];rfl
  | some C=>
    have yes:(physicalGate H rows o z).1=true:=(physical_gate_exact H rows o z hz scr G g).mpr (by change (program (H₀:=H) _ _ _ _ i).isSome=true;rw [P];rfl)
    obtain ⟨w,W⟩:=gate_row H rows o z scr hz G g yes
    obtain ⟨r,t,he,ht,_⟩:=accepted_tags rows o z w W
    let v:=cooked rows o z t (z.2.key.pegTag r) ht (gate_row H rows o z scr hz G g yes)
    let a:=recordCase rows o z hits hr hz G g hg hn F r t he ht v
    have old:=prepared_view (edgeVal (rowEdge rows)) o (List.finRange n) List.mem_finRange i v.w v.original C P
    have val:wordsRead a.charge.1=C.rationalRows:=a.actual_words.trans old.symm
    rw [show (emitRecord H rows o z scr hr hz G g hits).1=some a.charge.1 from congrArg Prod.fst (record_hit H rows o z scr hr hz G g hg hn hits F yes r t he ht)]
    exact congrArg some val
#print axioms emit_matrix_exact
end StaticMeter
end KiwiLean.R412.Routing.Diagram.Search
end
