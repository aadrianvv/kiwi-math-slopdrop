import KiwiLean.R412.SearchForestIndexedRead
import KiwiLean.R412.SearchForestSerialTape
import KiwiLean.R412.SearchForestBank
import KiwiLean.R412.SearchRawLP
import KiwiLean.R412.SearchMetadataTickets

/-! Eager physical arrays for the source and all listed forest ordinals.
All BFSs and tree-edge reads are paid before the LP or the bit tape is seen. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 420000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter
variable {X:Type} [Fintype X] [DecidableEq X]
def bakeGraph (edge:EdgeQ X) (c width:ℕ) (xs:List X) :=
  let t:=BFSWork.allPairs (edgeVal edge) xs
  (t.1,(t.2*(c+1)+xs.length^2+3)*(width+2)+5)
def graphBakeBill (m c width:ℕ):=(4*(m+2)^6*(c+1)+m^2+3)*(width+2)+5
theorem bakeGraph_work (edge:EdgeQ X) (c width:ℕ) (xs:List X) (hl:xs.length=Fintype.card X) :
    (bakeGraph edge c width xs).2≤graphBakeBill (Fintype.card X) c width := by
  have E:=ForestRead.all_probes (edgeVal edge) xs hl
  dsimp only [bakeGraph,graphBakeBill];rw [hl];gcongr
def resultEdge (t:Result X) (x y:X) := ForestRead.testWork x y t
theorem resultEdge_val (t:Result X): edgeVal (resultEdge t)=t.test := by
  funext x y;exact (ForestRead.testWork_exact x y t).1
theorem resultEdge_cost (t:Result X) (x y:X): (resultEdge t x y).2≤8*t.steps :=
  (ForestRead.testWork_exact x y t).2
def bakeOneTree (forest:List (Result X)) (xs:List X) (probe width:ℕ) (j:ℕ) :=
  let q:=ordinalRead forest j;let tree:=q.1.getD .leaf
  let t:=bakeGraph (resultEdge tree) probe width xs
  (t.1,q.2*(width+2)+t.2+4)
theorem bakeOneTree_val (ts:List (Result X)) (xs:List X) (c width j:ℕ):
    (bakeOneTree ts xs c width j).1=(BFSWork.allPairs (member ts j).test xs).1 := by
  simp only [bakeOneTree,bakeGraph,ordinalRead_val,resultEdge_val,member]
theorem bakeOneTree_cost (ts:List (Result X)) (xs:List X) (c width j:ℕ) (hl:xs.length=Fintype.card X):
    (bakeOneTree ts xs c width j).2≤(3*j+2)*(width+2)+graphBakeBill (Fintype.card X) c width+4 :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (ordinalRead_cost ts j))
    (bakeGraph_work _ _ _ xs hl)) _
def bakeTreeDeck (ts:List (Result X)) (xs:List X) (c width n:ℕ) :=
  let ord:=physicalRange n
  let a:=wholeList (fun j:Fin n=>bakeOneTree ts xs c width j.val) ord.1
  (a.1,ord.2*(width+2)+a.2+4)
theorem bakeTreeDeck_val (ts:List (Result X)) (xs:List X) (c width n:ℕ):
    (bakeTreeDeck ts xs c width n).1=(List.finRange n).map
      (fun j=>(j,(BFSWork.allPairs (member ts j.val).test xs).1)) := by
  simp only [bakeTreeDeck,wholeList_val,physicalRange_val,bakeOneTree_val]
theorem bakeTreeDeck_cost (ts:List (Result X)) (xs:List X) (c width n:ℕ) (hl:xs.length=Fintype.card X):
    (bakeTreeDeck ts xs c width n).2≤8*(n+1)^2*(width+2)+
      (1+n*((3*n+2)*(width+2)+graphBakeBill (Fintype.card X) c width+4+4))+4 := by
  let f:=fun j:Fin n=>bakeOneTree ts xs c width j.val
  have C:∀j:Fin n,(f j).2≤(3*n+2)*(width+2)+graphBakeBill (Fintype.card X) c width+4 := fun j=>
    (bakeOneTree_cost ts xs c width _ hl).trans (by gcongr;exact j.isLt.le)
  have pay:=wholeList_work f (physicalRange n).1 _ (fun j _=>C j)
  rw [physicalRange_val,List.length_finRange] at pay
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (physicalRange_cost n)) pay) 4
def treeBankRead {n:ℕ} (a:List (Fin n×ForestRead.Store X)) (width:ℕ) (j:Fin n) :=
  let t:=pegRead [] j a
  (t.1,t.2*(width+2)+2)
theorem treeBankRead_val (ts:List (Result X)) (xs:List X) (c width n:ℕ) (j:Fin n):
    (treeBankRead (bakeTreeDeck ts xs c width n).1 width j).1=(BFSWork.allPairs (member ts j.val).test xs).1 := by
  rw [treeBankRead,bakeTreeDeck_val]
  exact pegRead_on [] _ _ j (List.mem_finRange j)
theorem treeBankRead_cost {n:ℕ} (a:List (Fin n×ForestRead.Store X)) (width:ℕ) (j:Fin n):
    (treeBankRead a width j).2≤(3*a.length+1)*(width+2)+2 :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (pegRead_work ..)) _
#print axioms bakeTreeDeck_val
#print axioms bakeTreeDeck_cost
#print axioms treeBankRead_val
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
