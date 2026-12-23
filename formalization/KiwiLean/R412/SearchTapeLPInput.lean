import KiwiLean.R412.SearchNormalizedLPInput
import KiwiLean.R412.SearchTapeFiniteGate
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Adaptive
def admitRows (m : ℕ) (rows : List RawLine) :=
  let v:=normDeck m rows
  let z:=gather (fun p=>((p.1,(⟨p.2.1,p.2.2⟩:Inequality m)),3)) v.1
  (z.1,v.2+z.2+3)

end KiwiLean.R412.BitWork
