import KiwiLean.R412.SearchTapeGraphRounds
import KiwiLean.R412.SearchForestSerialTape

/-! The value retained between laps contains the actual immutable graph
bits and compiled catalogue; it is not reconstructed from the history
or rerun by the restart transition. Initial slot-state allocation and
enumeration are paid once. A returned archive is already a stored finite
set of binary words, not a row-dependent mathematical function. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
def initialRefs (ps:List (ActualPage H h n)):WireState (Fin ps.length) DiskFrame×ℕ:=
  let z:=wireLength ps
  let l:=physicalRange ps.length
  (l.1.map (fun i=>(i,none)),z.2*(z.1+2)+l.2+l.1.length*(z.1+3)+5)
theorem initialRefs_spec (ps:List (ActualPage H h n)):
    (initialRefs ps).1=(List.finRange ps.length).map (fun i=>(i,none)) ∧
    (initialRefs ps).2≤(3*ps.length+1)*(ps.length+2)+8*(ps.length+1)^2+ps.length*(ps.length+3)+5:=by
  constructor
  · exact congrArg (List.map (fun i:Fin ps.length=>(i,(none:Guarded (WireOffer DiskFrame))))) (physicalRange_val _)
  simp only [initialRefs,(wireLength_eq ps).1,(wireLength_eq ps).2,physicalRange_val,List.length_finRange]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left (physicalRange_cost _) _) _) 5

structure TapeMachine (H:Diagram V E) (h n:ℕ) where
  input:Word
  pages:List (ActualPage H h n)
  state:WireState (Fin pages.length) DiskFrame
def machineOpen (H:Diagram V E) (h n:ℕ) (bits:List Bool) (L:SourceLaws n bits) (len:bits.length=n^2)
    (hn:2≤n) (con:(sourceGraph n bits L).Connected):TapeMachine H h n×ℕ:=
  let p:=bareCode H h n bits L len hn con
  let init:=initialRefs p.1
  (⟨bits,p.1,init.1⟩,p.2+init.2+5)
def TapeMachine.step (g:TapeMachine H h n) (coins:Word):TapeMachine H h n×Guarded (DiskFrame×Fraction)×ℕ:=
  let z:=lap (deckWidth g.pages) (deckRun g.pages (physicalSubmit g.input)) g.state coins
  (⟨g.input,g.pages,z.1⟩,z.2.1,z.2.2+4)
theorem TapeMachine.retains (g:TapeMachine H h n) (coins:Word):
    (g.step coins).1.pages=g.pages ∧ (g.step coins).1.input=g.input:=⟨rfl,rfl⟩
#print axioms initialRefs_spec
#print axioms TapeMachine.retains
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
