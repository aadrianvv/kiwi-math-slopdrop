import KiwiLean.R412.SearchTapePageControl
import KiwiLean.R412.SearchTapePagePrize
import KiwiLean.R412.SearchMetadataCodeAttempt
/-! Read back a whole physical run at its literal original `Code`.
The two local invariants concern only records reached on this same
random input. Missing, rejected, and successful outcomes are all kept. -/
set_option autoImplicit false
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
/-- Uses all three original gate states, not just executions which yield a point. -/
theorem named_code_control (Q:cart.Topology C.scales M) (root:cart.root=C.base) (ev:dev.eq=cart.eq)
    (e1:∀x y,(cart.eq x y).1=true↔x=y) (e2:∀x y,(dev.edge x y).1=true↔x=y)
    (xs:List C.X) (es:List C.E) (Xall:∀x,x∈xs) (Eall:∀e,e∈es)
    (nx:xs.length=Fintype.card C.X) (ne:es.length=Fintype.card C.E) (b:CoinField C.words)
    (raw:List RawLine) (actual:linesView raw=namedView C.problem C.order)
    (cover:∀t,t∈C.order) (box:C.problem.box) (hb:C.problem.bits C.bits)
    (send:Sender C.X C.E (DiskFrame×Fraction) M C.l)
    (fields:let sh:=codeSheet C xs es (List.ofFn b)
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
        (some r) (some (fun j i x=>(paintCell rs cart.root ordinalTest (cart.tag M) j i x).1)) u.2.2)):
    offerView n (namedAttempt C cart dev xs es (List.ofFn b) raw send).1=
      CodeView C i j g (rollCode C xs es Xall Eall nx ne b):=by
  let sh:=codeSheet C xs es (List.ofFn b)
  let u:=rollCode C xs es Xall Eall nx ne b
  obtain ⟨f,s,p,_⟩:=codeSheet_words C xs es Xall Eall nx ne cart.eq dev.edge e1 e2 b
  let lp:=cart.attempt C.positive C.bits A raw sh
  have post (q:ActiveRecord (TapeStage C.X M) C.m) (live:lp.1=some (some q)) := 
    post_page_reads C.print C.chart C.scales C.aux C.diagram C.vertex g C.includeV cart dev C.positive
      ordinalTest ordinalTest_true u.2.1 u.2.2 (fun j l i x=>sh.paintWord cart.eq (j,l,i,x)) p
      q (fields q live) send dec pack (receipts q live) ev (fun st e rs _=>terminal q.1.point
        (st.mean C.positive cart.eq (cart.tag M)) (dev.reportSheet M C.l q.1 st).1 (receipts q live st e) rs)
  have link:=page_program_original C.print C.chart C.scales C.aux C.diagram C.vertex g C.includeV cart dev
    C.positive Q C.problem C.order cover C.bits box hb raw actual sh u f s send dec pack post
  rw [root] at link
  exact link
#print axioms named_code_control
end KiwiLean.R412.BitWork
