import KiwiLean.R412.SearchMetadataHostBoard
import KiwiLean.R412.SearchMetadataChartScan
import KiwiLean.R412.SearchTapeArray

/-! The finite physical chart board for every ordered augmented vertex
pair. A row is the full permitted route list together with every directed
leg and the exact remote trigger tested later by the point evaluator.
No board function on noncandidate unbounded paths is ever needed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 350000
namespace KiwiLean.R412.Routing.Diagram.Search.Shape
open Adaptive StaticMeter ForestMeter BitWork
variable {h:ℕ} (b:Shape h) {X:Type}
abbrev BoardRow (X:Type) := List (Route b.RawRays×ChartWord (b.Points (X:=X)) b.Cells×Bool)
def emitRoute (o:X) (x y:b.Points (X:=X)) (r:b.Cells→b.Points (X:=X)→Half×ℕ) (d k:ℕ)
    (p:Route b.RawRays×ChartWord (b.Points (X:=Bool)) b.Cells) :=
  let v:=b.spliceWords o x y p.2 k
  let t:=chartTrigger y.isRight d r v.1
  ((p.1,v.1,t.1),v.2+t.2+k+5)
def emitBoard (o:X) (tab:List (b.BoardKey×b.BoardAdvice))
    (tag:b.Points (X:=X)→b.Palette×ℕ) (r:b.Cells→b.Points (X:=X)→Half×ℕ)
    (d k:ℕ) (x y:b.Points (X:=X)) : b.BoardRow X×ℕ :=
  let p:=b.boardTemplateRead tab tag x y k
  let z:=gather (b.emitRoute o x y r d k) p.1
  (z.1,p.2+z.2+4)
theorem emitBoard_val (o:X) (tag:b.Points (X:=X)→b.Palette×ℕ) (r:b.Cells→b.Points (X:=X)→Half×ℕ)
    (d k:ℕ) (x y:b.Points (X:=X)) :
    (b.emitBoard o b.boardBook tag r d k x y).1=
      (b.templateRoutes (tag x).1 (tag y).1).map (fun a=>
        let v:=b.standardWords.full (fun z=>(tag z).1) x y a
        (a,v,(chartTrigger y.isRight d r v).1)) := by
  simp only [emitBoard,gather_rows,b.boardTemplateRead_val,adviceWords,List.map_map,Function.comp_def,emitRoute]
  apply List.map_congr_left
  intro a _
  rw [b.spliceWords_actual o x y (fun z=>(tag z).1) a k]

def emitBill (s k d w c u:ℕ):=
  let p:=(4*s+1)*(k+1)+4
  let v:=s*(farBill d w c+3)+2+3
  (u+u+6+(3*s+1)*(k+1)+4)+(1+s*(p+v+k+5+3))+4
theorem emitBoard_work (o:X) (tag:b.Points (X:=X)→b.Palette×ℕ) (r:b.Cells→b.Points (X:=X)→Half×ℕ)
    (d k w c u:ℕ) (x y:b.Points (X:=X))
    (T:∀z,(tag z).2≤u) (W:∀e z,(r e z).1.cap≤w) (C:∀e z,(r e z).2≤c) :
    (b.emitBoard o b.boardBook tag r d k x y).2≤emitBill (boardShelf h) k d w c u := by
  let s:=boardShelf h
  let q:=(b.chartKeys tag x y).1
  let book:=b.boardTemplateRead b.boardBook tag x y k
  have B :book.1=b.adviceWords q:=b.boardTemplateRead_val tag x y k
  have Caps:=b.adviceBounds q
  have Q : ∀p∈book.1,(b.emitRoute o x y r d k p).2≤
      ((4*s+1)*(k+1)+4)+(s*(farBill d w c+3)+2+3)+k+5 := by
    intro p hp;rw [B] at hp
    have H:=Caps.2 p hp
    have A:=(b.spliceWords_ticks o x y p.2 k).le.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 4 H) 1)) 4)
    have L : (b.spliceWords o x y p.2 k).1.length=p.2.length:=by simp only [spliceWords,mapRecords_val,List.length_map]
    have R:=chartTrigger_work y.isRight d w c r W C (b.spliceWords o x y p.2 k).1
    rw [L] at R
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add A (R.trans
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ H) 2) 3))) k) 5
  have L:=gather_cost _ book.1 _ Q
  have n:book.1.length≤s:=by rw [B];exact Caps.1
  exact Nat.add_le_add_right (Nat.add_le_add (b.boardTemplateRead_work tag x y k u T)
    (L.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ n) 1))) 4

namespace PreparedRow
open Markers Stretch.Cone.Run Spread
variable {b} [Fintype X] [DecidableEq X] {g:Adj X} {xs:List X} {c:b.Clues X} {D:ℕ} (w:b.PreparedRow g xs c D)
theorem metadata_board_rows (o:X) (tag:b.Points (X:=X)→b.Palette×ℕ) (r:b.Cells→b.Points (X:=X)→Half×ℕ)
    (T:∀z,(tag z).1=w.tag z) (R:∀e z,(r e z).1.read=w.feed e z) (k:ℕ) (x y:b.Points (X:=X)) :
    (b.emitBoard o b.boardBook tag r (20000*stepD (b:=b) (D:=D)) k x y).1=
    (b.templateRoutes (w.tag x) (w.tag y)).map (fun a=>
      let l:=b.standardWords.full w.tag x y a
      (a,l,(w.rawBoard b.standardWords (Route.candidates b.RawRays)).trigger x y a)) := by
  rw [b.emitBoard_val]
  simp only [T]
  apply List.map_congr_left;intro a _
  rw [w.metadata_trigger_actual r R _ y]
  rfl
#print axioms metadata_board_rows
end PreparedRow
#print axioms emitBoard_work
end KiwiLean.R412.Routing.Diagram.Search.Shape
