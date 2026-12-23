import KiwiLean.R412.SearchTerminalOrdinalReport
namespace KiwiLean.R412.BitWork
open Routing.Diagram.Search.StaticMeter Perturbation.Exact Bump.Exact
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]

theorem ReportStore.ordinalSignal_record (xs : FinBook X) (es : FinBook E) (w : ℕ) (r : ReportStore X E)
    (eq : X→X→Bool×ℕ) (edge : E→E→Bool×ℕ) {M m : ℕ} (a : Report X E M m) (H : r.Reads eq edge a) :
    let S:=(Carrier.report xs.equiv.symm es.equiv.symm a).S
    S=⟨fun e x=>(r.ordinalScore xs es w eq edge e x).1.read,fun e=>(r.ordinalLength es w edge e).1.read,
      S.forbidden,r.ordinalAmp.1.read,r.ordinalLong.1.read⟩ := by
  dsimp only
  let S:=(Carrier.report xs.equiv.symm es.equiv.symm a).S
  have B:=r.ordinalSignal_reads xs es w eq edge a H
  have sc : (fun e x=>(r.ordinalScore xs es w eq edge e x).1.read)=S.score:=funext fun e=>funext (B.1 e)
  have le : (fun e=>(r.ordinalLength es w edge e).1.read)=S.length:=funext B.2.1
  have am : r.ordinalAmp.1.read=S.amp:=B.2.2.1
  have lo : r.ordinalLong.1.read=S.longer:=B.2.2.2
  change S=_
  rw [sc,le,am,lo]

#print axioms ReportStore.ordinalSignal_record
end KiwiLean.R412.BitWork
