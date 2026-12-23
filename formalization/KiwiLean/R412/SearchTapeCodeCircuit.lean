import KiwiLean.R412.SearchTapeExpectedCode
/-! Bind graph execution in three named propositions. On concrete graph
codes this prevents expansion of the large clock program merely to form
the type of a partially applied proof. All three are literal definitions
of the already verified experiment. -/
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
def CircuitConclusion     (xs:List C.X) (es:List C.E) (Xall:∀x,x∈xs) (Eall:∀e,e∈es)
    (nx:xs.length=Fintype.card C.X) (ne:es.length=Fintype.card C.E) (b:CoinField C.words)
    (raw:List RawLine) (send:Sender C.X C.E (DiskFrame×Fraction) M C.l) : Prop :=
  ∀ (fields:let sh:=codeSheet C xs es (List.ofFn b)
      ∀q,(cart.attempt C.positive C.bits A raw sh).1=some (some q)→cart.Reads q.1 (C.scales.kit M q.1.point))
    (receipts:let sh:=codeSheet C xs es (List.ofFn b)
      ∀q,(cart.attempt C.positive C.bits A raw sh).1=some (some q)→∀st,q.2=some st→
      let aq:=st.mean C.positive cart.eq (cart.tag M)
      (dev.reportSheet M C.l q.1 st).1.Reads cart.eq dev.edge (C.chart.report C.scales C.l ⟨q.1.point,some aq,0⟩ aq))
    (terminal:let u:=rollCode C xs es Xall Eall nx ne b
      ∀(y:Point C.m)(st:Stage C.X M)(q:ReportStore C.X C.E),
      let r:=C.chart.report C.scales C.l ⟨y,some st,0⟩ st
      q.Reads cart.eq dev.edge r→∀(rs:List (Fin (C.l+4)×SplitRows C.X M)),
      offerView n (send q rs).1=mapPublic pack (C.print.finalAnswer C.chart C.scales C.aux C.diagram C.vertex g C.includeV
        (some r) (some (fun j i x=>(paintCell rs cart.root ordinalTest (cart.tag M) j i x).1)) u.2.2)),
    offerView n (namedAttempt C cart dev xs es (List.ofFn b) raw send).1=
      CodeView C i j g (rollCode C xs es Xall Eall nx ne b)

def CircuitInput     (xs:List C.X) (es:List C.E) (Xall:∀x,x∈xs) (Eall:∀e,e∈es)
    (nx:xs.length=Fintype.card C.X) (ne:es.length=Fintype.card C.E) (b:CoinField C.words)
: Prop :=
  ∀ (raw:List RawLine) (actual:linesView raw=namedView C.problem C.order)
    (cover:∀t,t∈C.order) (box:C.problem.box) (hb:C.problem.bits C.bits)
    (send:Sender C.X C.E (DiskFrame×Fraction) M C.l),
    CircuitConclusion C i j g cart dev xs es Xall Eall nx ne b raw send

def CircuitSetup : Prop :=
  ∀ (Q:cart.Topology C.scales M) (root:cart.root=C.base) (ev:dev.eq=cart.eq)
    (e1:∀x y,(cart.eq x y).1=true↔x=y) (e2:∀x y,(dev.edge x y).1=true↔x=y)
    (xs:List C.X) (es:List C.E) (Xall:∀x,x∈xs) (Eall:∀e,e∈es)
    (nx:xs.length=Fintype.card C.X) (ne:es.length=Fintype.card C.E) (b:CoinField C.words),
    CircuitInput C i j g cart dev xs es Xall Eall nx ne b

theorem code_circuit_setup : CircuitSetup C i j g cart dev :=
  named_code_control C i j g cart dev
#print axioms code_circuit_setup
end KiwiLean.R412.BitWork
