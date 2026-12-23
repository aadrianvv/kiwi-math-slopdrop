import KiwiLean.R412.SearchMetadataOrdinalDesk
import KiwiLean.R412.SearchMetadataDrawing
/-! Change only the global edge pointers of a physically printed form.
All repeated slots, ordinal vertices/edges/leaves, and rule flags stay
in place. Rebase is a bounded word scan, including on an invalid guess. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 450000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open ForestMeter Perturbation.Exact
variable {A B C E X:Type} {n m t v e l cap:ℕ}
def writeRows (k:ℕ) (f:A→B×ℕ) (xs:List A) :=
  let v:=wholeList f xs;let z:=mapRecords Prod.snd v.1;(z.1,v.2+z.2*(k+1)+4)
def writeCost (k n C:ℕ):=(1+n*(C+4))+(4*n+1)*(k+1)+4
theorem writeRows_val (k:ℕ) (f:A→B×ℕ) (xs:List A): (writeRows k f xs).1=xs.map (fun x=>(f x).1) := by
  simp only [writeRows,mapRecords_val,wholeList_val,List.map_map,Function.comp_def]
theorem writeRows_fee (k:ℕ) (f:A→B×ℕ) (xs:List A) (C:ℕ) (P:∀x∈xs,(f x).2≤C):
    (writeRows k f xs).2≤writeCost k xs.length C := by
  have B:=wholeList_work f xs C P
  have L:(wholeList f xs).1.length=xs.length:=by rw [wholeList_val,List.length_map]
  change (wholeList f xs).2+(mapRecords Prod.snd (wholeList f xs).1).2*(k+1)+4≤_
  rw [mapRecords_cost,L];exact Nat.add_le_add_right (Nat.add_le_add_right B _) 4
variable (book:FinBook E) [DecidableEq E]
def rebaseForm (f:PanelForms.Form E n m t):PanelForms.Form book.Id n m t :=
  let ⟨s,u,v,q,r,bk,fr,o,leaf,g,a,b⟩:=f
  ⟨s,u,v,book.equiv.symm ∘ q,r,bk,fr,o,leaf,g,a,b⟩
theorem rebase_legal (f:PanelForms.Form E n m t) (T:PanelForms.staticLegal f):
    PanelForms.staticLegal (rebaseForm book f) := by
  rcases f with ⟨s,u,v,q,r,bk,fr,o,leaf,g,a,b⟩
  exact ⟨book.equiv.symm.injective.comp T.inj,T.shape,T.sep⟩
def rebaseSafe (p:PanelForms.SafeForm E v e l):PanelForms.SafeForm book.Id v e l :=
  ⟨⟨p.val.1,p.val.2.1,p.val.2.2.1,rebaseForm book p.val.2.2.2⟩,rebase_legal book _ p.property⟩
def rebaseScript (p:PanelForms.Script B E v e l cap):PanelForms.Script B book.Id v e l cap :=
  ⟨p.1,fun j=>((p.2 j).1,rebaseSafe book (p.2 j).2)⟩
private theorem rebase_interpret [DecidableEq X] (xs:FinBook X) (q:PanelForms.Form E n m t) (tag:X→Bool):
    PanelForms.interpret (rebaseForm book q) (tag ∘ xs.equiv)=FinBook.rename xs book (PanelForms.interpret q tag) := by
  rcases q with ⟨s,u,v,f,r,bk,fr,o,leaf,g,a,b⟩;rfl
theorem rebase_selector [DecidableEq X] [DecidableEq B] (xs:FinBook X)
    (p:PanelForms.Script B E v e l cap) (tag:X→B) (j:Fin p.1.val):
    PanelForms.selector (rebaseScript book p) (tag ∘ xs.equiv) j=FinBook.rename xs book (PanelForms.selector p tag j) :=
  rebase_interpret book xs (p.2 j).2.val.2.2.2 (fun x=>decide (tag x=(p.2 j).1))
def writeBase (k:ℕ) (f:FormCells E n m t) :=
  let v:=writeRows k (fun p:Fin m×E=>let d:=book.locate k p.2;((p.1,d.1),d.2+k+3)) f.base
  let i:=book.locate k f.firstEdge
  let z:FormCells book.Id n m t:=⟨f.side,f.u,f.v,v.1,f.reverse,f.back,f.front,f.root,f.leaf,f.g,f.a,f.b,i.1⟩
  (z,v.2+i.2+k+7)
def cellCost (k L C:ℕ):=let c:=1+C*(k+4)+3;writeCost k L (c+k+3)+c+k+7
theorem writeBase_fee (k:ℕ) (f:FormCells E n m t): (writeBase book k f).2≤cellCost k f.base.length book.data.length := by
  let c:=1+book.data.length*(k+4)+3
  let g:=fun p:Fin m×E=>let d:=book.locate k p.2;((p.1,d.1),d.2+k+3)
  have A:=writeRows_fee k g f.base (c+k+3) (fun v _=>Nat.add_le_add_right (Nat.add_le_add_right (book.locate_spec k v.2).2 _) _)
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add A (book.locate_spec k f.firstEdge).2) k) 7
theorem writeBase_freeze (k:ℕ) (f:PanelForms.Form E n m t):
    (writeBase book k (freezeForm f)).1=freezeForm (rebaseForm book f) := by
  rcases f with ⟨s,u,v,q,r,bk,fr,o,leaf,g,a,b⟩
  simp only [writeBase,writeRows_val,freezeForm,rebaseForm,rows1,List.map_map,Function.comp_def,(book.locate_spec ..).1]
def writeBox (k:ℕ) (f:FormBox E):FormBox book.Id×ℕ :=
  let p:=writeBase book k f.2.2.2;(⟨f.1,f.2.1,f.2.2.1,p.1⟩,p.2+4)
theorem writeBox_seal (k:ℕ) (f:PanelForms.SafeForm E v e l):
    (writeBox book k (sealForm f)).1=sealForm (rebaseSafe book f) := by
  simp only [writeBox,sealForm,rebaseSafe,writeBase_freeze]
def writeFormRow {j:ℕ} (k:ℕ) (a:Fin j×Option (B×FormBox E)) : (Fin j×Option (B×FormBox book.Id))×ℕ :=
  match a.2 with
  | none=>((a.1,none),k+3)
  | some (c,f)=>let q:=writeBox book k f;((a.1,some (c,q.1)),q.2+2*k+5)
def writePanel {j:ℕ} (k:ℕ) (t:List (Fin j×Option (B×FormBox E))):=writeRows k (writeFormRow book k) t
theorem writePanel_exact (p:PanelForms.Script B E v e l cap) (k:ℕ):
    (writePanel book k (panelTable p)).1=panelTable (rebaseScript book p) := by
  simp only [writePanel,writeRows_val,panelTable,rows1,List.map_map,Function.comp_def,writeFormRow,writeBox_seal,rebaseScript] <;> rfl
theorem writePanel_fee (p:PanelForms.Script B E v e l cap) (k:ℕ):
    (writePanel book k (panelTable p)).2≤writeCost k cap (cellCost k e book.data.length+4+2*k+5) := by
  let c:=cellCost k e book.data.length+4+2*k+5
  have L:(panelTable p).length=p.1.val:=by simp only [panelTable,rows1,List.length_map,Finset.length_toList,Finset.card_univ,Fintype.card_fin]
  have B:=writeRows_fee k (writeFormRow book k) (panelTable p) c (by
    intro a ha
    change a∈Finset.univ.toList.map _ at ha
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp ha
    let f:=(p.2 j).2
    have H:=writeBase_fee book k (freezeForm f.val.2.2.2)
    have len:(freezeForm f.val.2.2.2).base.length=f.val.2.1.val:=by
      rcases J:f.val.2.2.2 with ⟨s,u,v,q,r,bk,fr,o,leaf,g,a,b⟩
      simp only [freezeForm,rows1,List.length_map,Finset.length_toList,Finset.card_univ,Fintype.card_fin]
    have m:f.val.2.1.val≤e:=Nat.le_of_lt_succ f.val.2.1.isLt
    change (writeBase book k (freezeForm f.val.2.2.2)).2+4+2*k+5≤c
    rw [len] at H
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (H.trans (by dsimp only [cellCost,writeCost];gcongr)) 4) _) 5)
  rw [L] at B
  exact B.trans (by have P:=Nat.le_of_lt_succ p.1.isLt;unfold writeCost;gcongr)
#print axioms rebase_selector
#print axioms writePanel_exact
#print axioms writePanel_fee
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
