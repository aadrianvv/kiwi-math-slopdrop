import KiwiLean.R412.SearchStaticMeasuredSolver
import KiwiLean.R412.SearchTapePhysicalNamesBase


/-! Every nonempty payload of the *concrete* graph-input printer supplies the
ordinal signed LP deck accepted by the tape solver, for its own original
program, without a witness or preselected row as input. Occurrence positions
are kept even when constraints repeat. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter BitWork SparseMeter
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
theorem bareCode_solver_input (bits:List Bool) (L:SourceLaws n bits) (len:bits.length=n^2) (hn:2≤n)
    (con:(sourceGraph n bits L).Connected) (p:FieldPage (JointField H h) n)
    (hp:p∈(bareCode H h n bits L len hn con).1) (imageV:PageMeta H p.1.1 p.1.2.1) (raw:List RawLine)
    (hv:p.2=some (imageV,raw)) :
    let o:=firstVertex n hn
    ∃C:Code (Fin n) H,program (H₀:=H) (flatAdj bits) o (List.finRange n) List.mem_finRange (inputOf o p.1)=some C ∧
      ∃e:raw.length=C.order.length,HoldsLineDeck raw (occSystem C.problem C.order e) := by
  obtain ⟨C,yes,table⟩:=bareCode_lp_input bits L len hn con p hp imageV raw hv
  exact ⟨C,yes,physical_names C.problem C.order raw table⟩
/-- The measured header and measured width are the arguments passed to
the dynamic gate. After transporting that width, its actual normalization
procedure produces both the original row semantics and certified binary
inputs at every occurrence. -/
theorem bareCode_gate_arguments (bits:List Bool) (L:SourceLaws n bits) (len:bits.length=n^2) (hn:2≤n)
    (con:(sourceGraph n bits L).Connected) (p:FieldPage (JointField H h) n)
    (hp:p∈(bareCode H h n bits L len hn con).1) (imageV:PageMeta H p.1.1 p.1.2.1) (raw:List RawLine)
    (hv:p.2=some (imageV,raw)) :
    let o:=firstVertex n hn
    ∃C:Code (Fin n) H,program (H₀:=H) (flatAdj bits) o (List.finRange n) List.mem_finRange (inputOf o p.1)=some C ∧
      imageV.img.col.length=C.m ∧ imageV.head.bits=C.bits ∧
      ∃e:raw.length=C.order.length,HoldsRows (occSystem C.problem C.order e) (admitRows C.m raw).1 ∧
        inputOK (admitRows C.m raw).1 := by
  obtain ⟨C,yes,m,b,H⟩:=bareCode_solver_dimensions bits L len hn con p hp imageV raw hv
  obtain ⟨e,rep⟩:=physical_names C.problem C.order raw (show linesView raw=namedView C.problem C.order from H)
  exact ⟨C,yes,m,b,e,admitRows_present raw (occSystem C.problem C.order e) rep⟩
#print axioms bareCode_gate_arguments
#print axioms bareCode_solver_input
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

