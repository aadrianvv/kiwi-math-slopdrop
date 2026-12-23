import KiwiLean.R412.SearchMetadataBoardRows
import KiwiLean.R412.SearchForestActualDeck
/-! Serialize the board over all real pairs once. Per-trajectory lookup
is a single physical key scan and returns a finite row with all words. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
namespace KiwiLean.R412.Routing.Diagram.Search.Shape
open Adaptive ForestMeter StaticMeter
variable {h:ℕ} (b:Shape h) {X:Type}
abbrev FrozenBoard (X:Type) := List ((b.Points (X:=X)×b.Points (X:=X))×b.BoardRow X)
def boardDeck (o:X) (tab:List (b.BoardKey×b.BoardAdvice))
    (tag:b.Points (X:=X)→b.Palette×ℕ) (rad:b.Cells→b.Points (X:=X)→Half×ℕ)
    (d k:ℕ) (xs:List (b.Points (X:=X))) : b.FrozenBoard X×ℕ :=
  let keys:=crossRecords xs xs
  let a:=wholeList (fun q=>b.emitBoard o tab tag rad d k q.1 q.2) keys.1
  (a.1,keys.2*(k+1)+a.2+4)
def boardDeckRead [DecidableEq X] (deck:b.FrozenBoard X) (k:ℕ) (x y:b.Points (X:=X)) :=
  let t:=pegRead [] (x,y) deck
  (t.1,t.2*(2*k+3)+4)
theorem boardDeckRead_exact [DecidableEq X] (o:X) (tab:List (b.BoardKey×b.BoardAdvice))
    (tag:b.Points (X:=X)→b.Palette×ℕ) (r:b.Cells→b.Points (X:=X)→Half×ℕ)
    (d k:ℕ) (xs:List (b.Points (X:=X))) (H:∀x,x∈xs) (x y:b.Points (X:=X)):
    (b.boardDeckRead (b.boardDeck o tab tag r d k xs).1 k x y).1=
      (b.emitBoard o tab tag r d k x y).1 := by
  dsimp only [boardDeckRead,boardDeck]
  rw [wholeList_val,crossRecords_val]
  apply pegRead_on [] _ _ (x,y)
  exact List.mem_product.mpr ⟨H x,H y⟩
theorem boardDeckRead_fee [DecidableEq X] (a:b.FrozenBoard X) (k:ℕ) (x y:b.Points (X:=X)):
    (b.boardDeckRead a k x y).2≤(3*a.length+1)*(2*k+3)+4 :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (pegRead_work ..)) 4
theorem boardDeck_fee (o:X) (tag:b.Points (X:=X)→b.Palette×ℕ) (r:b.Cells→b.Points (X:=X)→Half×ℕ)
    (d k w c u:ℕ) (xs:List (b.Points (X:=X)))
    (T:∀z,(tag z).2≤u) (W:∀e z,(r e z).1.cap≤w) (C:∀e z,(r e z).2≤c) :
    (b.boardDeck o b.boardBook tag r d k xs).2≤
      (ForestMeter.crossCost xs.length xs.length)*(k+1)+
      (1+xs.length^2*(emitBill (boardShelf h) k d w c u+4))+4 := by
  let keys:=crossRecords xs xs
  let f:=fun q:b.Points (X:=X)×b.Points (X:=X)=>b.emitBoard o b.boardBook tag r d k q.1 q.2
  have P:=wholeList_work f keys.1 _ (fun j _=>b.emitBoard_work o tag r d k w c u j.1 j.2 T W C)
  have size:keys.1.length=xs.length^2:=by rw [crossRecords_val,List.length_product,pow_two]
  rw [size] at P
  have R:=crossRecords_cost xs xs
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ R) P) 4
#print axioms boardDeckRead_exact
#print axioms boardDeck_fee
end KiwiLean.R412.Routing.Diagram.Search.Shape
