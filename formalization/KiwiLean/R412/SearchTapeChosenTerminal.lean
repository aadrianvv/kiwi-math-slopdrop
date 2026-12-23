import KiwiLean.R412.SearchTapeCodeCircuit
/-! Transmit a verified terminal on one lottery to an equal original roll, without changing any report, point, paint table, or shifted name. -/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 270000
namespace KiwiLean.R412.BitWork
open Routing Stretch.Cone.Run Bump Bump.Exact Perturbation Perturbation.Exact Shifts.Exact Adaptive Adaptive.ExactLP PrivateGrid
variable {n:ℕ} {Y F U Z:Type} {H:Diagram Y F} [Fintype F] [DecidableEq F] (C:Code (Fin n) H)
    (i:(C.X⊕C.Z)≃Z) (j:C.split.Gap≃U) (g:Adj (Fin n))
    (cart:ClockCart C.X C.I C.m) (dev:ReportDevice C.X C.I C.E C.L C.N C.m C.n)
set_option quotPrecheck false
local notation "M" => 4096*C.j
local notation "A" => namedCut C
local notation "dec" => fun z:DiskFrame×Fraction=>(z.1.interpret n,z.2.read)
local notation "pack" => C.namedBox i j
attribute [local irreducible] Fintype.card codeSheet

def ChosenTerminal (send:Sender C.X C.E (DiskFrame×Fraction) M C.l) (u:C.Tape):Prop:=
      ∀(y:Point C.m)(st:Stage C.X M)(q:ReportStore C.X C.E),
      let r:=C.chart.report C.scales C.l ⟨y,some st,0⟩ st
      q.Reads cart.eq dev.edge r→∀(rs:List (Fin (C.l+4)×SplitRows C.X M)),
      offerView n (send q rs).1=mapPublic pack (C.print.finalAnswer C.chart C.scales C.aux C.diagram C.vertex g C.includeV
        (some r) (some (fun j i x=>(paintCell rs cart.root ordinalTest (cart.tag M) j i x).1)) u.2.2)
theorem terminal_in_roll (xs:List C.X) (es:List C.E) (Xall:∀x,x∈xs) (Eall:∀e,e∈es)
    (nx:xs.length=Fintype.card C.X) (ne:es.length=Fintype.card C.E)
    (send:Sender C.X C.E (DiskFrame×Fraction) M C.l)
    (lot:CoinField C.words≃C.Tape) (eq:rollCode C xs es Xall Eall nx ne=lot) (b:CoinField C.words)
    (valid:ChosenTerminal C i j g cart dev send (lot b)):
    ChosenTerminal C i j g cart dev send (rollCode C xs es Xall Eall nx ne b):=by
  rw [eq]; exact valid
#print axioms terminal_in_roll
end KiwiLean.R412.BitWork
