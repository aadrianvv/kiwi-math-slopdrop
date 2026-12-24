import KiwiLean.R412.SearchTerminalPublishedOriginal
import KiwiLean.R412.SearchMetadataFinishArrays

/-! The terminal publisher reads the actual dense typed topology. No
pre-selected semantic host frame is supplied to the executable. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.BitWork
open Routing Perturbation.Exact Bump.Exact Stretch.Cone.Run Scheme.Catalogue.Junctions PrivateGrid
open Routing.Diagram.Search.StaticMeter
open Adaptive
variable {n e f y z g t : ℕ}

def storedPublish (outIndex : (Fin n⊕Fin z)≃Fin t)
    (a : FinishArrays n e f y z g) (w : ℕ) (rows : List (Fin e))
    (order : Fin e→List (Fin n)×ℕ) (dist : Fin n→Fin n→ℕ×ℕ) (size : ℕ)
    (graph : Adj (Fin g)) (extras permit crowded : Bool×ℕ) :
    Guarded (DiskFrame×Fraction)×ℕ :=
  let edge:=fun i=>a.edge.atId w i
  let gap:=fun i=>a.gap.atId w i
  let hs:=fun i=>((gap i).1.a,(gap i).2+1)
  let ht:=fun i=>((gap i).1.b,(gap i).2+1)
  publishGate outIndex rows (fun i=>(edge i).1.piece) (fun i=>(gap i).1.src) (fun i=>(gap i).1.dst)
    (fun i=>(edge i).1.closed) order dist size n hs ht
    (a.vertex.atId w) graph (a.input.atId w) extras permit crowded

variable {X I E A F L Q Y Z : Type}
  [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [Fintype Q]
  [Fintype F] [DecidableEq F] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]
variable {m M N l k q : ℕ} {sizes : E→ℕ}

theorem storedPublish_original (ix : X≃Fin n) (ie : E≃Fin e) (hf : F≃Fin f) (iz : Z≃Fin z)
    (hy : Y≃Fin y) (iq : Q≃Fin q) (outIndex : (Fin n⊕Fin z)≃Fin t)
    (J : Blueprint X E A F Z) (W : Menu X I E Q) (B : Tables X I L E N m sizes)
    (aux : Finset X) (s : Accepted X E M m l k)
    (D : Diagram Y F) (u : Y→X⊕Z) (graph : Adj (Fin g)) (mt : Fin g→X⊕Z)
    (a : FinishArrays n e f y z g) (w : ℕ) (rows : List (Fin e))
    (extras permit crowded : Bool×ℕ) (order : Fin e→List (Fin n)×ℕ) (dist : Fin n→Fin n→ℕ×ℕ)
    (hrows : rows=J.edges.map ie)
    (hpiece : ∀ i,(a.edge.atId w i).1.piece=hf (J.piece (ie.symm i)))
    (hclosed : ∀ i,(a.edge.atId w i).1.closed=J.closed (ie.symm i))
    (hsrc : ∀ i,(a.gap.atId w i).1.src=(ix.sumCongr iz) (J.src (hf.symm i)))
    (hdst : ∀ i,(a.gap.atId w i).1.dst=(ix.sumCongr iz) (J.dst (hf.symm i)))
    (hturn : a.diagram w=D.renameHost hy hf)
    (hmarks : ∀ i,(a.vertex.atId w i).1=(ix.sumCongr iz) (u (hy.symm i)))
    (hemb : ∀ i,(a.input.atId w i).1=(ix.sumCongr iz) (mt i))
    (hex : extras.1=decide (W.extras=aux.card))
    (hp : permit.1=(Carrier.tests iq (Carrier.bins ix ie (W.bins B aux s.report l))).permit l M k)
    (hc : crowded.1=(Carrier.tests iq (Carrier.bins ix ie (W.bins B aux s.report l))).crowded (Carrier.paint ix s.colors) (Carrier.grid ix ie s.grid))
    (ho : ∀ a,(order a).1=Carrier.orders (Carrier.blueprint ix ie hf iz J) (Carrier.accepted ix ie s)
      (B.vertices.map ix) (10*B.b^2*s.report.S.amp*(ampScale W.Δ M)) a)
    (hd : ∀ x y,(dist x y).1=Greedy.mappedDist ix J.d x y) (hn : 0<n) :
    terminalMap (fun p=>(p.1.interpret g,p.2.read))
      (storedPublish outIndex a w rows order dist J.size graph extras permit crowded).1 =
    terminalMap (fun p=>((⟨_,_,(ix.sumCongr iz)∘mt,((p.1.rename (ix.sumCongr iz)).reedge hf)⟩:Proposal (Fin g)),p.2))
      (J.finalAnswer W B aux D u graph mt (some s.report) (some s.colors) s.grid) := by
  let J' := Carrier.blueprint ix ie hf iz J
  let hs:=fun i=>((a.gap.atId w i).1.a,(a.gap.atId w i).2+1)
  let ht:=fun i=>((a.gap.atId w i).1.b,(a.gap.atId w i).2+1)
  have E₁ : (fun i=>(hs i).1)=(D.renameHost hy hf).src:=congrArg Diagram.src hturn
  have E₂ : (fun i=>(ht i).1)=(D.renameHost hy hf).dst:=congrArg Diagram.dst hturn
  have H := publishedOriginal_read ix ie hf iz hy iq outIndex J W B aux s D u graph mt extras permit crowded
    order dist hs ht (a.vertex.atId w) (a.input.atId w) E₁ E₂ (funext hmarks) (funext hemb) hex hp hc ho hd hn
  have P : (fun i=>(a.edge.atId w i).1.piece)=J'.piece:=funext hpiece
  have C : (fun i=>(a.edge.atId w i).1.closed)=J'.closed:=funext hclosed
  have S : (fun i=>(a.gap.atId w i).1.src)=J'.src:=funext hsrc
  have T : (fun i=>(a.gap.atId w i).1.dst)=J'.dst:=funext hdst
  change terminalMap (fun p=>(p.1.interpret g,p.2.read))
    (publishGate outIndex rows (fun i=>(a.edge.atId w i).1.piece) (fun i=>(a.gap.atId w i).1.src)
      (fun i=>(a.gap.atId w i).1.dst) (fun i=>(a.edge.atId w i).1.closed)
      order dist J.size n hs ht (a.vertex.atId w) graph (a.input.atId w) extras permit crowded).1=_
  rw [P,C,S,T,hrows]
  exact H

#print axioms storedPublish_original
end KiwiLean.R412.BitWork
