import KiwiLean.R412.SearchTapePagePrize
import KiwiLean.R412.SearchRawFairWords
/-! Observing a code on an equal sample map cannot alter its interpreted output. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Classical
namespace KiwiLean.R412.BitWork
open Routing Stretch.Cone.Run PrivateGrid
variable {n w:ℕ} {Y E X F:Type} {H:Diagram Y E} [Fintype E] [DecidableEq E]
theorem codeView_roll_congr (C:Code (Fin n) H)(i:(C.X⊕C.Z)≃X)(j:C.split.Gap≃F)(g:Adj (Fin n))
    (e f:CoinField w≃C.Tape)(same:e=f)(b:CoinField w):
    CodeView C i j g (e b)=CodeView C i j g (f b):=congrArg (fun q:CoinField w≃C.Tape=>CodeView C i j g (q b)) same
#print axioms codeView_roll_congr
end KiwiLean.R412.BitWork
