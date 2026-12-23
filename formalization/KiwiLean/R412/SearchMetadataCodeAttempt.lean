import KiwiLean.R412.SearchTapeCodeSheet
import KiwiLean.R412.SearchTapePageRunner
import KiwiLean.R412.SearchTapeSenderCastBase
/-! An explicitly typed application to the published random words.
Keeping the Code symbolic preserves its very own stored finite instances. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option quotPrecheck false
noncomputable section
namespace KiwiLean.R412.BitWork
open Adaptive Routing PrivateGrid
variable {V Y E:Type} {H:Diagram Y E} (C:Code V H)
abbrev namedCut := cutBound C.N (@Fintype.card C.X C.xFin)
def namedAttempt (cart:ClockCart C.X C.I C.m) (dev:ReportDevice C.X C.I C.E C.L C.N C.m C.n)
    (xs:List C.X) (es:List C.E) (word:Word) (raw:List RawLine)
    (send:Sender C.X C.E (DiskFrame×Fraction) (4096*C.j) C.l):Guarded (DiskFrame×Fraction)×ℕ:=
  pageAttempt (m:=C.m) (n:=C.n) (l:=C.l) (T:=C.steps) (t:=2*(C.l+4))
    cart dev C.positive C.bits (namedCut C) raw (codeSheet C xs es word) send
#print axioms namedAttempt
end KiwiLean.R412.BitWork
