import KiwiLean.R412.SearchTerminalFinalAnswer
import KiwiLean.R412.SearchTapeVerifiedFrame
import KiwiLean.R412.SearchTapeFiniteRound

/-! The physical published binary archive is interpreted as the literal
original answer under the stored carrier maps. This theorem consumes
the measured terminal guard, ordered lanes, and pretabulated topology;
it does not assume equality of heterogeneous Proposal types. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.BitWork

def terminalMap {α β : Type*} (f : α→β) (s : Option (Option α)) : Option (Option β) :=
  s.map (Option.map f)
open Routing Perturbation.Exact Bump.Exact Stretch.Cone.Run Scheme.Catalogue.Junctions PrivateGrid
open scoped Classical
variable {X I E A F L Q Y Z : Type}
  [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [Fintype Q]
  [Fintype F] [DecidableEq F] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]
variable {n e f z t y m M N l k g q : ℕ} {sizes : E→ℕ}

theorem publishedOriginal_read (ix : X≃Fin n) (ie : E≃Fin e) (hf : F≃Fin f) (iz : Z≃Fin z)
    (hy : Y≃Fin y) (iq : Q≃Fin q) (outIndex : (Fin n⊕Fin z)≃Fin t)
    (J : Blueprint X E A F Z) (W : Menu X I E Q) (B : Tables X I L E N m sizes)
    (aux : Finset X) (s : Accepted X E M m l k)
    (D : Diagram Y F) (u : Y→X⊕Z) (graph : Adj (Fin g)) (mt : Fin g→X⊕Z)
    (extras permit crowded : Bool×ℕ) (order : Fin e→List (Fin n)×ℕ) (dist : Fin n→Fin n→ℕ×ℕ)
    (hs ht : Fin f→Fin y×ℕ) (marks : Fin y→(Fin n⊕Fin z)×ℕ) (emb : Fin g→(Fin n⊕Fin z)×ℕ)
    (hsrc : (fun i=>(hs i).1)=(D.renameHost hy hf).src)
    (hdst : (fun i=>(ht i).1)=(D.renameHost hy hf).dst)
    (hmarks : (fun i=>(marks i).1)=(ix.sumCongr iz)∘u∘hy.symm)
    (hemb : (fun i=>(emb i).1)=(ix.sumCongr iz)∘mt)
    (hex : extras.1=decide (W.extras=aux.card))
    (hp : permit.1=(Carrier.tests iq (Carrier.bins ix ie (W.bins B aux s.report l))).permit l M k)
    (hc : crowded.1=(Carrier.tests iq (Carrier.bins ix ie (W.bins B aux s.report l))).crowded (Carrier.paint ix s.colors) (Carrier.grid ix ie s.grid))
    (ho : ∀ a,(order a).1=Carrier.orders (Carrier.blueprint ix ie hf iz J) (Carrier.accepted ix ie s)
      (B.vertices.map ix) (10*B.b^2*s.report.S.amp*(ampScale W.Δ M)) a)
    (hd : ∀ x y,(dist x y).1=Greedy.mappedDist ix J.d x y) (hn : 0<n) :
    let J' := Carrier.blueprint ix ie hf iz J
    terminalMap (fun p=>(p.1.interpret g,p.2.read))
      (publishGate outIndex J'.edges J'.piece J'.src J'.dst J'.closed order dist J'.size n hs ht marks graph emb
        extras permit crowded).1 =
    terminalMap (fun p=>((⟨_,_,(ix.sumCongr iz)∘mt,((p.1.rename (ix.sumCongr iz)).reedge hf)⟩:Proposal (Fin g)),p.2))
      (J.finalAnswer W B aux D u graph mt (some s.report) (some s.colors) s.grid) := by
  dsimp only
  let J' := Carrier.blueprint ix ie hf iz J
  have H := publishGate_actual outIndex J'.edges J'.piece J'.src J'.dst J'.closed order dist J'.size n hs ht marks graph emb extras permit crowded hn
  have D' : (⟨fun i=>(hs i).1,fun i=>(ht i).1⟩:Diagram (Fin y) (Fin f))=D.renameHost hy hf :=
    congrArg₂ Diagram.mk hsrc hdst
  have O := terminalOriginal_read ix ie hf iz hy iq outIndex J s (W.bins B aux s.report l)
    B.vertices (10*B.b^2*s.report.S.amp*(ampScale W.Δ M)) D u graph mt extras permit crowded order dist hp hc ho hd
  have card : Fintype.card X=n := (Fintype.card_congr ix).trans (Fintype.card_fin n)
  have F := finalAnswer_literal J W B aux D u graph mt s
  rw [card] at F
  unfold terminalMap
  rw [H]
  dsimp only at O
  rw [D',hmarks,hemb]
  rw [hex,←F] at O
  have E := congrArg (fun r : Guarded (Frame (Fin n⊕Fin z) (Fin f)×ℚ) =>
      r.map (Option.map (fun p=>((⟨_,_,(ix.sumCongr iz)∘mt,p.1⟩:Proposal (Fin g)),p.2)))) O
  simpa only [Option.map_map,Function.comp_def] using E

#print axioms publishedOriginal_read
end KiwiLean.R412.BitWork
