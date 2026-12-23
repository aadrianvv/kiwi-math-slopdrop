import KiwiLean.R412.SearchTerminalCarrierBlueprint
import KiwiLean.R412.SearchTerminalFinish

/-! Final physical outcome is compared with the literal original
typed terminal branch through the computed carrier bijections. Only
already-measured guard and ordered-path certificates are read here. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.BitWork
open Routing Perturbation.Exact Bump.Exact Stretch.Cone.Run Scheme.Catalogue.Junctions PrivateGrid
open scoped Classical
variable {X E F B Y A Q : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F] [Fintype Y] [DecidableEq Y] [Fintype B] [DecidableEq B] [Fintype Q]
variable {n e f z t y m M l k g q : ℕ}

theorem terminalOriginal_read (ix : X≃Fin n) (ie : E≃Fin e) (hf : F≃Fin f) (ib : B≃Fin z)
    (hy : Y≃Fin y) (iq : Q≃Fin q) (outIndex : (Fin n⊕Fin z)≃Fin t)
    (J : Blueprint X E A F B) (s : Accepted X E M m l k) (Z : Bins X E Q)
    (rows : List X) (U : ℚ) (D : Diagram Y F) (u : Y→X⊕B) (graph : Adj (Fin g)) (mt : Fin g→X⊕B)
    (extras permit crowded : Bool×ℕ) (order : Fin e→List (Fin n)×ℕ) (dist : Fin n→Fin n→ℕ×ℕ)
    (hp : permit.1=(Carrier.tests iq (Carrier.bins ix ie Z)).permit l M k)
    (hc : crowded.1=(Carrier.tests iq (Carrier.bins ix ie Z)).crowded (Carrier.paint ix s.colors) (Carrier.grid ix ie s.grid))
    (ho : ∀ a,(order a).1=Carrier.orders (Carrier.blueprint ix ie hf ib J) (Carrier.accepted ix ie s) (rows.map ix) U a)
    (hd : ∀ x y,(dist x y).1=Greedy.mappedDist ix J.d x y) :
    let J' := Carrier.blueprint ix ie hf ib J
    (terminalTry extras permit crowded
      (terminalFinish outIndex J'.edges J'.piece J'.src J'.dst J'.closed order dist J'.size n
        (D.renameHost hy hf) ((ix.sumCongr ib)∘u∘hy.symm) graph ((ix.sumCongr ib)∘mt))).1.map (Option.map (fun p=>(p.1,p.2.read))) =
      (if extras.1&&Z.permit l M k then
          if Z.crowded s.colors s.grid then none else
            some (Carrier.finish J s rows U D u graph mt n)
        else some none).map (Option.map (fun q=>((q.1.rename (ix.sumCongr ib)).reedge hf,q.2))) := by
  dsimp only
  let J':=Carrier.blueprint ix ie hf ib J
  have H:=terminalFinish_read outIndex J'.edges J'.piece J'.src J'.dst J'.closed order dist J'.size n
    (D.renameHost hy hf) ((ix.sumCongr ib)∘u∘hy.symm) graph ((ix.sumCongr ib)∘mt)
  have E : (terminalFinish outIndex J'.edges J'.piece J'.src J'.dst J'.closed order dist J'.size n
      (D.renameHost hy hf) ((ix.sumCongr ib)∘u∘hy.symm) graph ((ix.sumCongr ib)∘mt)).1.map (fun p=>(p.1,p.2.read))=
      Carrier.finish J' (Carrier.accepted ix ie s) (rows.map ix) U (D.renameHost hy hf)
        ((ix.sumCongr ib)∘u∘hy.symm) graph ((ix.sumCongr ib)∘mt) n := by
    have EO : (fun i=>(order i).1)=Carrier.orders J' (Carrier.accepted ix ie s) (rows.map ix) U :=
      funext ho
    have ED : (fun x y=>(dist x y).1)=J'.d := funext (fun x=>funext (hd x))
    rw [H,EO,ED]
    rfl
  have F:=Carrier.guard_finish ix ie hf ib hy iq Z s extras.1 J rows U D u graph mt n
  have branch : (terminalTry extras permit crowded
      (terminalFinish outIndex J'.edges J'.piece J'.src J'.dst J'.closed order dist J'.size n
        (D.renameHost hy hf) ((ix.sumCongr ib)∘u∘hy.symm) graph ((ix.sumCongr ib)∘mt))).1.map
        (Option.map (fun p=>(p.1,p.2.read))) =
      (if extras.1&&(Carrier.tests iq (Carrier.bins ix ie Z)).permit l M k then
        if (Carrier.tests iq (Carrier.bins ix ie Z)).crowded (Carrier.paint ix s.colors) (Carrier.grid ix ie s.grid) then none else
          some (Carrier.finish J' (Carrier.accepted ix ie s) (rows.map ix) U (D.renameHost hy hf)
            ((ix.sumCongr ib)∘u∘hy.symm) graph ((ix.sumCongr ib)∘mt) n)
      else some none) := by
    unfold terminalTry
    rw [hp,hc]
    split <;> try rfl
    split
    · rfl
    · exact congrArg some E
  exact branch.trans F

#print axioms terminalOriginal_read
end KiwiLean.R412.BitWork
