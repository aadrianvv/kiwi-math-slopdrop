import KiwiLean.R412.SearchMetadataCodeAttempt
import KiwiLean.R412.SearchTapeGuardedPaint
/-! Contract of the genuine publisher, universally over exactly the retained
LP and paint outcomes of the very same incoming signed coin sheet. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.BitWork
open Adaptive Routing PrivateGrid
variable {V Y E:Type} {H:Diagram Y E}
def codeKeeps (C:Code V H) (cart:ClockCart C.X C.I C.m) (dev:ReportDevice C.X C.I C.E C.L C.N C.m C.n)
    (xs:List C.X) (es:List C.E) (word:Word) (raw:List RawLine)
    (send:Sender C.X C.E (DiskFrame×Fraction) (4096*C.j) C.l) (J:ℕ):Prop :=
  let M:=4096*C.j
  let sh:=codeSheet C xs es word
  let gate:=cart.attempt (m:=C.m) (N:=C.N) (l:=C.l) (t:=2*(C.l+4)) (T:=C.steps) C.positive C.bits (namedCut C) raw sh
  ∀(q:ActiveRecord (TapeStage C.X M) C.m),gate.1=some (some q) →
    ∀(st:TapeStage C.X M),q.2=some st →
      let report:=(dev.reportSheet M C.l q.1 st).1
      let paint:=checkedPaint C.positive cart.xs cart.root cart.eq (cart.tag M)
        (fun j v i x=>sh.paintWord cart.eq (j,v,i,x)) (report.distance dev.eq)
      ∀rows,paint.1=some (some rows) → (send report rows).2≤J
#print axioms codeKeeps
end KiwiLean.R412.BitWork
