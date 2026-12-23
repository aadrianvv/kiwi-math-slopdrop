import KiwiLean.R412.SearchForestIndexedTape
import KiwiLean.R412.SearchForestSerialTape
/-! Read back, deep-copy and physically emit every chronological tree of each
real full serial candidate, including its spread parameter and both seam
tapes. Reads use the stored shape and owner coordinates, not graph search or
equality of semantic functions. -/
set_option autoImplicit false
open SimpleGraph
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone.Run Stretch
variable {h n:ℕ} {X:Type} [Fintype X]
abbrev SerialHit (h:ℕ) (X:Type) := ℕ×Option (Σb:Shape h,Hit b X)
def rowRead (d:List (Σb:Shape h,ReadPage b X)) (z:SerialCell h X) : List (SerialHit h X)×ℕ :=
  let m:=Fintype.card (z.2.key.Points (X:=X))
  let r:=physicalRange (m^2)
  let a:=wholeList (fun k:Fin (m^2)=>lookupForest d z.2.shapeId z.2.ownerId k.val) r.1
  let c:=mapRecords (fun p=>(p.1.val,p.2)) a.1
  (c.1,r.2+a.2+c.2+6)
def rowReadCost (h n K:ℕ) :=
  let y:=(n+4*h)^2
  8*(y+1)^2+(1+y*((n+2)^K+4))+(4*y+1)+6
theorem rowReadGrowth (h K:ℕ) : VisitGrowth id (fun n:ℕ=>rowReadCost h n K) := by
  have n:=VisitGrowth.self (id:ℕ→ℕ);have y:=(n.add (VisitGrowth.const (4*h))).pow 2
  have z:=((n.add (VisitGrowth.const 2)).pow K).add (VisitGrowth.const 4)
  have f:=((VisitGrowth.const 8).mul ((y.add (VisitGrowth.const 1)).pow 2)).add ((VisitGrowth.const 1).add (y.mul z))
  exact (f.add (((VisitGrowth.const 4).mul y).add (VisitGrowth.const 1))).add (VisitGrowth.const 6)
def rowExpected (g:Adj X) (xs:List X) (o:X) [DecidableEq X] (z:SerialCell h X) : List (SerialHit h X) :=
  let b:=z.2.key;let c:b.Clues X:=(pegFun o z.2.pegs,pegFun o z.2.sample,pegFun o z.2.probe)
  let T:=Shape.PreparedRow.rowRecords (b:=b) (c:=c) (g:=g) (xs:=xs) o;let m:=Fintype.card (b.Points (X:=X))
  (List.finRange (m^2)).map (fun k=>(k.val,some ⟨b,(z.2.pegs,member T k.val)⟩))
theorem true_serial_reads (h:ℕ) : ∃K,∀ (n:ℕ) (bits:List Bool) (o:Fin n) (G:SimpleGraph (Fin n)),
    bits.length=n^2→Represents (flatAdj bits) G→G.Connected→2≤n→
    ∀z∈(storedSerial h (List.finRange n)).1,
      let a:=rowRead (tapeForestDeck h n bits o).1 z
      a.1=rowExpected (flatAdj bits) (List.finRange n) o z ∧ a.2≤(n+2)^K := by
  obtain ⟨K,hK⟩:=whole_tape_indexed_forest h;obtain ⟨L,hL⟩:=rowReadGrowth h K
  refine ⟨L,?_⟩;intro n bits o G len H hg hn z hz
  let b:=z.2.key;let m:=Fintype.card (b.Points (X:=Fin n));let y:=(n+4*h)^2
  let c:b.Clues (Fin n):=(pegFun o z.2.pegs,pegFun o z.2.sample,pegFun o z.2.probe)
  let xs:=List.finRange n;let d:=tapeForestDeck h n bits o
  let T:=Shape.PreparedRow.rowRecords (b:=b) (c:=c) (g:=flatAdj bits) (xs:=xs) o
  have idx:=rawSerial_addresses h xs o z hz;have trueWord:=rawSerial_peg_index h xs z hz
  let f:=fun k:Fin (m^2)=>lookupForest d.1 z.2.shapeId z.2.ownerId k.val
  have positive:0<queryUnit h n:=by unfold queryUnit querySide;positivity
  have each (k:Fin (m^2)) : (f k).1=some ⟨b,(z.2.pegs,member T k.val)⟩ ∧ (f k).2≤(n+2)^K := by
    obtain ⟨p,hp,_,value,cost⟩:=(hK n bits o G len H hg hn).2 b c z.2.shapeId z.2.ownerId k.val idx.1 idx.2 k.isLt
    have e:p=z.2.pegs:=Option.some.inj (hp.symm.trans trueWord)
    rw [e] at value
    refine ⟨value,?_⟩
    exact (Nat.le_mul_of_pos_right _ positive).trans ((Nat.le_add_left _ _).trans cost)
  let r:=physicalRange (m^2);let A:=wholeList f r.1;let C:=mapRecords (fun p:Fin (m^2)×_ =>(p.1.val,p.2)) A.1
  have mcap:m≤n+4*h := by simpa only [Fintype.card_fin] using augmented_size b (Fin n)
  have cy:m^2≤y:=Nat.pow_le_pow_left mcap 2
  have rl:r.1.length=m^2:=by rw [show r.1=List.finRange (m^2) from physicalRange_val _,List.length_finRange]
  have al:A.1.length=m^2:=by rw [show A.1=r.1.map (fun k=>(k,(f k).1)) from wholeList_val ..,List.length_map,rl]
  have rc:r.2≤8*(y+1)^2 := (physicalRange_cost _).trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (Nat.add_le_add_right cy 1) 2))
  have aCost:=wholeList_work f r.1 ((n+2)^K) (fun k _=>(each k).2)
  rw [rl] at aCost
  have ac:A.2≤1+y*((n+2)^K+4):=aCost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ cy) 1)
  have cc:C.2≤4*y+1 := by rw [show C.2=4*A.1.length+1 from mapRecords_cost ..,al];exact Nat.add_le_add_right (Nat.mul_le_mul_left _ cy) _
  constructor
  · change C.1=(List.finRange (m^2)).map _
    simp only [C,A,mapRecords_val,wholeList_val,r,physicalRange_val,List.map_map]
    apply List.map_congr_left;intro k _;exact congrArg (Prod.mk k.val) (each k).1
  · change r.2+A.2+C.2+6≤_
    exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add rc ac) cc) 6).trans (hL n)
#print axioms true_serial_reads
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

