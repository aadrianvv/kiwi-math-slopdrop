import KiwiLean.R412.SearchMetadataSetupFinish
import KiwiLean.R412.SearchTerminalCarrierBlueprint
/-! Correctness of the stored finish arrays for every actual row, even
one which never admits a winning run. Source names and split/fresh edge
names use the physical listings' own bijections. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 450000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive ForestMeter Perturbation.Exact Bump.Exact Markers Stretch.Cone.Run Stretch Spread BitWork
open scoped Classical
noncomputable section
variable {h n D:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h}
  {c:b.Clues (Fin n)} {g:Adj (Fin n)} {allX:List (Fin n)} (w:b.PreparedRow g allX c D)
  (p:Placement H b) (scr:b.Script) [Nonempty b.Cells] (o:Fin n) (all:∀x,x∈allX)
  (xs:FinBook (b.Points (X:=Fin n))) (es:FinBook b.Cells) (k u:ℕ)
set_option quotPrecheck false
local notation "A" => verifierBooks p
local notation "G" => w.toCode p scr o all
local notation "J" => Carrier.blueprint xs.equiv.symm es.equiv.symm (A).gaps.equiv.symm (A).fresh.equiv.symm (G).print
local notation "C" => (setupFinish A xs es k b.ruleEnds p.socketDeck o).1
theorem physicalEdges (i:es.Id):
    ((C).edge.atId u i).1=⟨(J).left i,(J).right i,(J).closed i,(J).piece i⟩ := by
  let ed:=edgeCellAt A xs es k b.ruleEnds p.socketDeck o
  have K:((C).edge.atId u i).1=(ed i).1:=tabDense_read _ k ed u i
  rw [K]
  change EdgeCell.mk (planTip xs es k b.ruleEnds o false i).1 (planTip xs es k b.ruleEnds o true i).1
    (planClosed es k p.socketDeck i).1 ((A).pieceAt es k i).1=_
  rw [(planTip_read xs es k o i).1,(planTip_read xs es k o i).2,planClosed_val,pieceAt_reads]
  simp only [Placement.printedCovered,Placement.socketDeck,hostQuery_read,Option.getD_some]
  rfl
theorem physicalGaps (i:(A).gaps.Id):
    let d:=(G).diagram.renameHost (A).verts.equiv.symm (A).gaps.equiv.symm
    ((C).gap.atId u i).1=⟨(J).src i,(J).dst i,d.src i,d.dst i⟩ := by
  dsimp only
  let gp:=gapCellAt A xs k
  have K:((C).gap.atId u i).1=(gp i).1:=tabDense_read _ k gp u i
  rw [K]
  let d:=p.split.diagram.turn p.flip
  have F:((A).splitEnds.atId k i).1=((A).verts.equiv.symm (d.src ((A).gaps.equiv i)),
      (A).verts.equiv.symm (d.dst ((A).gaps.equiv i))):=freezeField_exact ..
  change GapCell.mk ((A).nodeAt xs k _).1 ((A).nodeAt xs k _).1 ((A).splitEnds.atId k i).1.1
    ((A).splitEnds.atId k i).1.2=_
  rw [F,nodeAt_reads,nodeAt_reads,Equiv.apply_symm_apply,Equiv.apply_symm_apply];rfl
theorem physicalNodes (i:(A).verts.Id) (v:Fin n):
    ((C).vertex.atId u i).1=(xs.equiv.symm.sumCongr (A).fresh.equiv.symm) ((G).vertex ((A).verts.equiv i)) ∧
    ((C).input.atId u v).1=(xs.equiv.symm.sumCongr (A).fresh.equiv.symm) ((G).includeV v) :=
  ⟨(tabDense_read _ k ((A).nodeAt xs k) u i).trans (nodeAt_reads xs k p i),
   (tabDense_read _ k ((A).sourceAt xs k) u v).trans ((A).sourceAt_read xs k v).1⟩
theorem physicalTurn :
    (C).diagram u=(G).diagram.renameHost (A).verts.equiv.symm (A).gaps.equiv.symm := by
  apply congrArg₂ Diagram.mk
  · funext i;exact congrArg GapCell.a (physicalGaps w p scr o all xs es k u i)
  · funext i;exact congrArg GapCell.b (physicalGaps w p scr o all xs es k u i)
#print axioms physicalEdges
#print axioms physicalGaps
#print axioms physicalNodes
#print axioms physicalTurn
end
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
