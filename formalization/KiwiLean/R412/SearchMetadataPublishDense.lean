import KiwiLean.R412.SearchTerminalStoredPublish
import KiwiLean.R412.SearchMetadataVisitTrace
import KiwiLean.R412.SearchMetadataSourceJudge
/-! Final physical topology/graph surcharge. It is not a hypothetical
tariff per call: the rendered paths and all possible adjacency searches
are traversed on their real data. Only the original matrix bits are a
source input. All branches, including retry and wrong guesses, enjoy
the same bounds. The semantic output stays byte-for-byte unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace KiwiLean.R412.BitWork
open Routing Diagram.Search Diagram.Search.StaticMeter Diagram.Search.ForestMeter Stretch.Cone.Run PrivateGrid
variable {n z e f y v:ℕ}
def publishDense (a:FinishArrays n e f y z v) (k:ℕ) (rows:List (Fin e))
    (order:Fin e→List (Fin n)×ℕ) (dist:Fin n→Fin n→ℕ×ℕ) (size:ℕ)
    (bits:List Bool) (ex pe cr:Bool×ℕ):Guarded (DiskFrame×Fraction)×ℕ :=
  let touch:=visitRange f (pathVisits a k rows order)
  let fixed:=hostVisits a k
  let src:=judgeGraph v k bits
  let result:=storedPublish finSumFinEquiv a k rows order dist size
      (fun x y=>(tapeProbe bits x y).1) ex pe cr
  (result.1,result.2+touch+fixed+src.2+8)
theorem publishDense_read (a:FinishArrays n e f y z v) (k:ℕ) (rows:List (Fin e))
    (order:Fin e→List (Fin n)×ℕ) (dist:Fin n→Fin n→ℕ×ℕ) (size:ℕ)
    (bits:List Bool) (ex pe cr:Bool×ℕ):
    (publishDense a k rows order dist size bits ex pe cr).1=
    (storedPublish finSumFinEquiv a k rows order dist size (flatAdj bits) ex pe cr).1 := by
  have E:(fun x y:Fin v=>(tapeProbe bits x y).1)=flatAdj bits:=funext fun x=>funext fun y=>seekCell_val .. 
  change (storedPublish _ _ _ _ _ _ _ _ _ _ _).1=_
  rw [E]
def publishDenseBill (n z e f y v k r P K N B C guard:ℕ):ℕ:=
  let E:=finishLookupBill e f y v k+1
  let F:=examineBill (n+z) f y v n (max N B) (P+2) (ordinalPathBill n z (n+z) f P K r)
      (ordinalFeeBill n z (n+z) f C r) (2*(f*(P+2)))+3
  (guard+F+4+bakeBill n z f y v r P K N B C E+4)+
    visitBound f (perPathBound n z e f y v k r P K)+hostVisitBound n z e f y v k+
    (8*(v+1)^2+graphBakeBill v (tapeReadCost v) k+4)+8
theorem publishDense_fee (a:FinishArrays n e f y z v) (k:ℕ) (rows:List (Fin e))
    (order:Fin e→List (Fin n)×ℕ) (dist:Fin n→Fin n→ℕ×ℕ) (size:ℕ)
    (bits:List Bool) (bound:bits.length≤v^2) (ex pe cr:Bool×ℕ) (P K B C:ℕ)
    (hp:∀i,(order i).1.length≤P) (hk:∀i,(order i).2≤K)
    (hb:∀i j,(dist i j).1≤B) (hc:∀i j,(dist i j).2≤C):
    (publishDense a k rows order dist size bits ex pe cr).2≤
      publishDenseBill n z e f y v k rows.length P K size B C (ex.2+pe.2+cr.2) := by
  let g:=fun x y:Fin v=>(tapeProbe bits x y).1
  let E:=finishLookupBill e f y v k
  let ed:=fun i=>a.edge.atId k i;let gp:=fun i=>a.gap.atId k i
  let hs:=fun i=>((gp i).1.a,(gp i).2+1);let ht:=fun i=>((gp i).1.b,(gp i).2+1)
  have f':=(a.lookup_fee k)
  have H:=publishGate_cost finSumFinEquiv rows (fun i=>(ed i).1.piece) (fun i=>(gp i).1.src)
    (fun i=>(gp i).1.dst) (fun i=>(ed i).1.closed) order dist size n hs ht
    (a.vertex.atId k) g (a.input.atId k) ex pe cr P K B C (E+1) hp hk hb hc
    (fun i=>Nat.add_le_add_right (f'.2.1 i) 1) (fun i=>Nat.add_le_add_right (f'.2.1 i) 1)
    (fun i=>(f'.2.2.1 i).trans (Nat.le_succ E)) (fun i=>(f'.2.2.2 i).trans (Nat.le_succ E))
  have T:=visitRange_cost f (pathVisits a k rows order) _ (pathVisits_cost a k rows order P K hp hk)
  have W:=(judgeGraph_spec v k bits bound).1.trans (Nat.add_le_add_right (Nat.add_le_add_right (physicalRange_cost v) _) 4)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add H T)
    (hostVisits_cost a k)) W) 8
#print axioms publishDense_read
#print axioms publishDense_fee
end KiwiLean.R412.BitWork
