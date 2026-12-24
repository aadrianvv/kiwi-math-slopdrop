import KiwiLean.R412.SearchMetadataSourceJudge
import KiwiLean.R412.SearchMetadataAccessorCore
import KiwiLean.R412.SearchForestRawBits
import KiwiLean.R412.SearchTerminalExamineCost
/-! Paid source distances for the terminal test. Raw adjacency comes from
the one input bit stream, even on nonsymmetric invalid tapes. The BFS bank
is built once; a later pair query pays for scanning the actual saved data. -/
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace KiwiLean.R412.BitWork
open Routing Diagram.Search Diagram.Search.StaticMeter Diagram.Search.ForestMeter Stretch.Cone.Run
variable {v:ℕ}
/-- Literal ordered pair traffic of the final score kernel, prior to
applying the per-probe tape multiplier. The order reverses in the
score loop; the complete product table covers both directions. -/
def bfsTicks (g:Adj (Fin v)) (xs:List (Fin v)):List (Fin v×Fin v)→ℕ
  | []=>0
  | p::l=>(BFSWork.distance g xs p.1 p.2).2+bfsTicks g xs l
theorem bfsTicks_table (g:Adj (Fin v)) (xs:List (Fin v)) (l:List (Fin v×Fin v)):
    bfsTicks g xs l≤(BFSWork.table g xs l).2 := by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    change (BFSWork.distance g xs p.1 p.2).2+bfsTicks g xs l≤
      (BFSWork.distance g xs p.1 p.2).2+1+(BFSWork.table g xs l).2
    omega
theorem judgeGraph_pays_tape (v k:ℕ) (bits:List Bool) (bound:bits.length≤v^2):
    let xs:=List.finRange v;let g:=flatAdj (n:=v) bits
    (∀x y,(tapeProbe bits x y).1=g x y ∧ (tapeProbe bits x y).2≤tapeReadCost v) ∧
    bfsTicks g xs (xs ×ˢ xs)*tapeReadCost v≤(judgeGraph v k bits).2 := by
  let xs:=List.finRange v;let g:=flatAdj (n:=v) bits
  have E:edgeVal (tapeProbe (n:=v) bits)=g:=funext fun x=>funext fun y=>(tapeProbe_heat bits bound x y).1
  let t:=BFSWork.allPairs g xs
  have T:bfsTicks g xs (xs ×ˢ xs)≤t.2:=bfsTicks_table g xs _
  refine ⟨tapeProbe_heat bits bound,?_⟩
  have W:bfsTicks g xs (xs ×ˢ xs)*tapeReadCost v≤t.2*(tapeReadCost v+1):=
    Nat.mul_le_mul T (Nat.le_succ _)
  have L:t.2*(tapeReadCost v+1)≤(t.2*(tapeReadCost v+1)+v^2+3)*(k+2):=
    (by omega : t.2*(tapeReadCost v+1)≤t.2*(tapeReadCost v+1)+v^2+3).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  change _≤(physicalRange v).2+(((BFSWork.allPairs (edgeVal (tapeProbe bits)) (physicalRange v).1).2*
      (tapeReadCost v+1)+(physicalRange v).1.length^2+3)*(k+2)+5)+4
  rw [E,physicalRange_val,List.length_finRange]
  have add_pay (x u:ℕ):x≤u+(x+5)+4:=by omega
  exact W.trans (L.trans (add_pay _ _))
#print axioms judgeGraph_pays_tape
end KiwiLean.R412.BitWork
