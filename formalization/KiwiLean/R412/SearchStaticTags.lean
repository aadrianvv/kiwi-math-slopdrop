import KiwiLean.R412.SearchStaticClimb
import KiwiLean.R412.SearchStaticWords
import KiwiLean.R412.SearchForestRawBits
import KiwiLean.R412.SearchForestAugmentedTables
import KiwiLean.R412.SearchForestActualDeck
/-! Raw static filter from the literal source tape. This materializes every
candidate tag by real predecessor searches and seam probes. It is defined
and agrees with the original colour table even on a bad guess. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter
variable {h n:ℕ}
abbrev Cells (n:ℕ) := List ((Fin n×Fin n)×Bool)
def clues (o:Fin n) (r:SurveyRow h (Fin n)) : r.key.Clues (Fin n) :=
  (pegFun o r.pegs,pegFun o r.sample,pegFun o r.probe)
def seamToll (h:ℕ) := 9*h+16
def edgeToll (m:ℕ) := 4*m^2+5*m+12
def readColour (rows:Cells n) (o:Fin n) (r:SurveyRow h (Fin n)) (D:ℕ) (root:r.key.Nodes)
    (x:r.key.Points (X:=Fin n)) :=
  let b:=r.key;let m:=Fintype.card (b.Points (X:=Fin n));let xs:=b.points (List.finRange n)
  let e:=hairProbe rows r.pegs o;let d:=fun u v=>rankQ e (edgeToll m) xs v u
  climbQ (b.measurements (clues o r)) e d (seamToll h) D xs (.inr root) (Executable.rawSeams b) (b.pegTag root) m x

theorem readColour_val (rows:Cells n) (o:Fin n) (r:SurveyRow h (Fin n)) (D:ℕ) (root:r.key.Nodes)
    (x:r.key.Points (X:=Fin n)) :
    (readColour rows o r D root x).1=r.key.colourFrom (edgeVal (rowEdge rows)) (List.finRange n) (clues o r) D root x := by
  let b:=r.key;let m:=Fintype.card (b.Points (X:=Fin n));let xs:=b.points (List.finRange n)
  let e:=hairProbe rows r.pegs o;let d:=fun u v=>rankQ e (edgeToll m) xs v u
  have v:∀u,u∈xs:=b.points_complete List.mem_finRange
  have he:edgeVal e=b.augmented (edgeVal (rowEdge rows)) (clues o r):=hairProbe_actual b (clues o r) o rows r.pegs (fun _=>rfl)
  have hd:(fun u v=>(d u v).1)=Recovery.distances (edgeVal e) := by
    funext u w;exact congrFun (rankQ_val e (edgeToll m) xs v w) u
  unfold readColour;rw [climbQ_val];change Recovery.climb _ (fun u v=>(d u v).1) D (edgeVal e) _ _ _ _ _ x=_
  rw [hd,he];rfl

theorem readColour_work (rows:Cells n) (o:Fin n) (r:SurveyRow h (Fin n)) (D:ℕ) (root:r.key.Nodes)
    (hr:rows.length≤n^2) (hp:r.pegs.length≤Fintype.card r.key.Nodes) (x:r.key.Points (X:=Fin n)) :
    let m:=Fintype.card (r.key.Points (X:=Fin n));let c:=edgeToll m
    (readColour rows o r D root x).2≤2+m*tagStep c (rankCost m c) (seamToll h) m (Executable.rawSeams r.key).length := by
  let b:=r.key;let m:=Fintype.card (b.Points (X:=Fin n));let xs:=b.points (List.finRange n)
  let e:=hairProbe rows r.pegs o;let d:=fun u v=>rankQ e (edgeToll m) xs v u
  have mval:m=n+Fintype.card b.Nodes:=by change Fintype.card (Fin n⊕b.Nodes)=_;rw [Fintype.card_sum,Fintype.card_fin]
  have hl:xs.length=m:=listing_size _ (b.points_complete List.mem_finRange) (points_unique b _ (List.nodup_finRange n))
  have nodes:Fintype.card b.Nodes≤m:=mval ▸ Nat.le_add_left _ _
  have A:∀x y,(e x y).2≤edgeToll m:=hairProbe_work rows r.pegs o m (hr.trans (Nat.pow_le_pow_left (by omega) 2)) (hp.trans nodes)
  have Dst:∀x y,(d x y).2≤rankCost m (edgeToll m):=fun x y=>rankQ_work e _ xs hl y x
  have H:=climbQ_work (b.measurements (clues o r)) e d _ _ (seamToll h) D A Dst xs (.inr root) (Executable.rawSeams b) (b.pegTag root) m x
  rw [hl] at H;exact H

def tagCells (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) :=
  let b:=z.2.key;let xs:=b.points (List.finRange n)
  match (Executable.rawNodes b).head? with
  | none => (none,2)
  | some root =>
    let t:=wholeList (readColour rows o z.2 z.1.val root) xs
    (some t.1,t.2+xs.length*4+5)
theorem tagCells_val (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) :
    (tagCells rows o z).1=(z.2.key.colourTable (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val).map
      (fun f=>(z.2.key.points (List.finRange n)).map (fun x=>(x,f x))) := by
  cases e:(Executable.rawNodes z.2.key).head? <;> simp only [tagCells,Shape.colourTable,e,Option.map_none,Option.map_some,wholeList_val,readColour_val]
theorem tape_tags_val (bits:List Bool) (o:Fin n) (z:SerialCell h (Fin n)) :
    (tagCells (tapeCells n bits).1 o z).1=(z.2.key.colourTable (flatAdj bits) (List.finRange n) (clues o z.2) z.1.val).map
      (fun f=>(z.2.key.points (List.finRange n)).map (fun x=>(x,f x))) := by
  rw [tagCells_val,tapeCells_eq]
#print axioms tape_tags_val
#print axioms readColour_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
