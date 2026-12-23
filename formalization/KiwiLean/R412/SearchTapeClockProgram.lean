import KiwiLean.R412.SearchTapePhysicalBox
import KiwiLean.R412.SearchTapeClockInputs
import KiwiLean.R412.SearchTapeProbeChooser
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
section
open Bump Bump.Exact PrivateGrid Adaptive Adaptive.ExactLP Clock.ExactClock
variable {X I E L ι:Type} {m M N A l t T:ℕ} {n:E→ℕ}

def ClockCart.inspect (p:ClockCart X I m) (hm:0<M) (v:TapeRow m) (s:TapeStage X M) (N:ℕ) :=
  wordInspect s.tree hm p.eq (p.tag M) p.baseAt p.extraAt v p.xs N


def ClockCart.attempt (p:ClockCart X I m) (hm:0<M) (b A:ℕ) (rows:List RawLine)
    (sh:SupplySheet X E (outer m A) M N l T t):=
  printedWordGate m b A rows (fun v s=>p.inspect hm v s N) (fun v j=>p.play hm sh v j) id

end

#print axioms ClockCart.attempt
end KiwiLean.R412.BitWork
