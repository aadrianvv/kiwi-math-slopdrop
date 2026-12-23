import KiwiLean.R412.SearchTapeCodeCircuit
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
def CircuitBooks : Prop :=
  ∀ (xs:List C.X) (es:List C.E) (Xall:∀x,x∈xs) (Eall:∀e,e∈es)
    (nx:xs.length=Fintype.card C.X) (ne:es.length=Fintype.card C.E) (b:CoinField C.words),
    CircuitInput C i j g cart dev xs es Xall Eall nx ne b

theorem circuit_comparators (ok:CircuitSetup C i j g cart dev)
    (Q:cart.Topology C.scales M) (root:cart.root=C.base) (ev:dev.eq=cart.eq)
    (e1:∀x y,(cart.eq x y).1=true↔x=y) (e2:∀x y,(dev.edge x y).1=true↔x=y):CircuitBooks C i j g cart dev:=ok Q root ev e1 e2
def InitialControl : Prop :=
  ∀ (Q:cart.Topology C.scales M) (root:cart.root=C.base) (ev:dev.eq=cart.eq)
    (e1:∀x y,(cart.eq x y).1=true↔x=y) (e2:∀x y,(dev.edge x y).1=true↔x=y),CircuitBooks C i j g cart dev
theorem initial_control : InitialControl C i j g cart dev := code_circuit_setup C i j g cart dev
#print axioms initial_control
#print axioms circuit_comparators
end KiwiLean.R412.BitWork
