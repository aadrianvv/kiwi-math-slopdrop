import KiwiLean.R412.SearchMetadataExpandedTable
import KiwiLean.R412.SearchMetadataOrdinalMask
import KiwiLean.R412.SearchMetadataDeskPayload
/-! An actual expanded chart desk has every (form, scale) once and is
usable directly by the pointwise terminal checker. Blueprint data still
uses the unexpanded original form order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 550000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork ForestMeter Perturbation.Exact
variable {B E:Type} {a q v e e' l cap:ℕ}
structure TestDesk (B E:Type) (a q:ℕ) where
  names:FinBook (Fin a×Fin q)
  cells:List (names.Id×Option (B×FormBox E))
theorem repeated_agrees (s:PanelForms.Script B (Fin e) v e' l cap) (q:ℕ)
    (b:FinBook (Fin s.1.val×Fin q)) (desk:List (Fin s.1.val×Option (B×FormBox (Fin e)))) (w:ℕ)
    (P:∀i,(storedForm desk w i).1=some ((s.2 i).1,sealForm (s.2 i).2)):
    DeskAgrees (repeatScript s q b) w (repeatTable b desk w).1 := by
  refine ⟨fun i=>(repeatTable_read b desk w i).trans (P _),(repeatTable_length b desk w).le⟩
private theorem panelLength {T U : Type} {v e j cap : ℕ} (p : PanelForms.Script T U v e j cap) :
    (panelTable p).length=p.1.val := by
  simp only [panelTable,rows1,List.length_map,Finset.length_toList,Finset.card_univ,Fintype.card_fin]

namespace Snapshot
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h}
  {p:Placement H b} {scr:b.Script} {I C:Type} (s:Snapshot b I C p scr n)
  (D:OrdinalPage (b.Points (X:=Fin n)) I b.Cells)
def testDesk (q:ℕ):TestDesk b.Palette D.es.Id scr.1.val q×ℕ:=
  let w:=s.width;let t:=pairBook scr.1.val q w;let f:=s.ordinalForms D
  let c:=repeatTable t.1 f.1 w
  (⟨t.1,c.1⟩,t.2+f.2+c.2+w+6)
theorem testDesk_model (matchDesk:s.panel=panelTable scr) (q:ℕ):
    let u:=(s.testDesk D q).1
    DeskAgrees (repeatScript (rebaseScript D.es scr) q u.names) s.width u.cells := by
  let u:=pairBook scr.1.val q s.width
  have P:(s.ordinalForms D).1=panelTable (rebaseScript D.es scr):=by
    change (writePanel D.es s.width s.panel).1=_;rw [matchDesk,writePanel_exact]
  exact repeated_agrees (rebaseScript D.es scr) q u.1 (s.ordinalForms D).1 s.width
    (fun i=>by rw [P];exact (storedForm_spec ..).1)
theorem testDesk_pay (matchDesk:s.panel=panelTable scr) (q:ℕ): (s.testDesk D q).2≤
    pairBookFee scr.1.val q s.width+
      writeCost s.width b.scriptCap (cellCost s.width (Fintype.card b.Cells) D.es.data.length+4+2*s.width+5)+
      repeatBill (scr.1.val*q) scr.1.val s.width+s.width+6:=by
  let t:=pairBook scr.1.val q s.width;let f:=s.ordinalForms D
  have P:f.1=panelTable (rebaseScript D.es scr):=by change (writePanel _ _ s.panel).1=_;rw [matchDesk,writePanel_exact]
  have F:f.2≤writeCost s.width b.scriptCap (cellCost s.width (Fintype.card b.Cells) D.es.data.length+4+2*s.width+5):=by
    change (writePanel _ _ s.panel).2≤_;rw [matchDesk];exact writePanel_fee D.es scr s.width
  have L:f.1.length=scr.1.val:=by
    exact (congrArg List.length P).trans (panelLength (rebaseScript D.es scr))
  have T:=pairBook_spec scr.1.val q s.width
  have U:=repeatTable_fee t.1 f.1 s.width
  rw [L,show t.1.data.length=scr.1.val*q from T.2.1] at U
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add T.2.2 F) U) _) 6
#print axioms testDesk_model
#print axioms testDesk_pay
end Snapshot
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
