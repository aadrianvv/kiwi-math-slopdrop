import KiwiLean.R412.SearchForestStockCost

/-! The entire raw serial preprocessing: bounded distortion/spread trials,
every fixed-host shape, every owner tape, and two independent seam tapes.
Decoding is exactly the existing executable stock stream, not just a
surjection or a collection of potentially successful rows. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
variable {X A B:Type} {h:ℕ}
def physicalRange : (r:ℕ)→List (Fin r)×ℕ
  | 0 => ([],1)
  | r+1 => let z:=physicalRange r;let m:=mapRecords Fin.succ z.1;(0::m.1,z.2+m.2+4)
theorem physicalRange_val (r:ℕ) : (physicalRange r).1=List.finRange r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [physicalRange,mapRecords_val,ih,List.finRange_succ]
theorem physicalRange_cost (r:ℕ) : (physicalRange r).2≤8*(r+1)^2 := by
  induction r with
  | zero => decide
  | succ r ih =>
    change (physicalRange r).2+(mapRecords Fin.succ (physicalRange r).1).2+4≤_
    rw [mapRecords_cost,physicalRange_val,List.length_finRange];nlinarith
theorem emitBlocks_size (f:A→List B×ℕ) (as:List A) (l:ℕ) (h:∀a∈as,(f a).1.length≤l) :
    (emitBlocks f as).1.length≤as.length*l := by
  induction as with
  | nil => simp [emitBlocks]
  | cons a as ih =>
    have H:=h a (List.mem_cons_self);have F:=ih (fun u hu=>h u (List.mem_cons_of_mem _ hu))
    change ((f a).1++(emitBlocks f as).1).length≤_
    rw [List.length_append,List.length_cons,Nat.succ_mul];omega
def surveyBlocks (h:ℕ) (xs:List X) :=
  let s:=stampRecords 0 (Executable.stock h).shape
  let a:=emitBlocks (fun z=>surveyPage z.1 z.2 xs) s.1
  (a.1,s.2+a.2+4)
theorem surveyBlocks_mean (h:ℕ) (xs:List X) (o:X) :
    (surveyBlocks h xs).1.map (SurveyRow.mean o)=(Executable.stock h).shape.flatMap ((Executable.stock h).row o xs) := by
  let S:=Executable.stock h
  simp only [surveyBlocks,emitBlocks_val,stampRecords_val,List.map_flatMap,surveyPage_mean]
  calc _ = (S.shape.zipIdx.map Prod.fst).flatMap (S.row o xs) := by rw [List.flatMap_map]
       _ = _ := by rw [List.zipIdx_map_fst]
theorem surveyBlocks_address (h:ℕ) (xs:List X) (o:X) (r:SurveyRow h X) (hr:r∈(surveyBlocks h xs).1) :
    (Executable.stock h).shape[r.shapeId]?=some r.key ∧
    (words o xs ((Executable.stock h).nodes r.key))[r.ownerId]?=some (pegFun o r.pegs) := by
  simp only [surveyBlocks,emitBlocks_val,stampRecords_val] at hr
  obtain ⟨⟨b,i⟩,hp,he⟩:=List.mem_flatMap.mp hr
  exact surveyPage_index b i o xs r (indexed_member hp) he

def blocksCost (h n:ℕ) :=
  let z:=(Executable.stock h).shape.length
  (5*z+1)+(1+z*(pageCost h n+2*pageLen h n+4))+4
def blocksLen (h n:ℕ) := (Executable.stock h).shape.length*pageLen h n
theorem surveyBlocks_budget (h:ℕ) (xs:List X) :
    (surveyBlocks h xs).2≤blocksCost h xs.length ∧ (surveyBlocks h xs).1.length≤blocksLen h xs.length := by
  let L:=(Executable.stock h).shape;let s:=stampRecords 0 L
  let f:=fun z:Shape h×ℕ=>surveyPage z.1 z.2 xs
  have H (z:Shape h×ℕ) := surveyPage_bounds z.1 z.2 xs
  have cost:=emitBlocks_cost f s.1 _ _ (fun z _=>H z);have len:=emitBlocks_size f s.1 _ (fun z _=>(H z).2)
  have size:s.1.length=L.length := by rw [show s.1=L.zipIdx from stampRecords_val ..,List.length_zipIdx]
  rw [size] at cost len
  exact ⟨Nat.add_le_add_right (Nat.add_le_add (stampRecords_cost ..).le cost) 4,len⟩
variable [Fintype X]
abbrev SerialCell (h:ℕ) (X:Type) [Fintype X] := Fin (4*Fintype.card X+1)×SurveyRow h X
def rawSerial (h:ℕ) (xs:List X) : List (SerialCell h X)×ℕ :=
  let a:=physicalRange (4*Fintype.card X+1);let b:=surveyBlocks h xs
  let t:=crossRecords a.1 b.1
  (t.1,a.2+b.2+t.2+5)
def serialMean (o:X) (z:SerialCell h X) : Guess h X := (z.1,z.2.mean o)
theorem rawSerial_eq (h:ℕ) (xs:List X) (o:X) :
    (rawSerial h xs).1.map (serialMean o)=(Executable.stock h).serial o xs := by
  let l:=List.finRange (4*Fintype.card X+1);let b:=(surveyBlocks h xs).1
  have c:=projected_grid l b id (SurveyRow.mean o) id
  change _=((l.map id) ×ˢ (b.map (SurveyRow.mean o))).map id at c
  simp only [rawSerial,crossRecords_val,physicalRange_val]
  exact c.trans (by simp [b,l,surveyBlocks_mean,Stock.serial])
theorem rawSerial_addresses (h:ℕ) (xs:List X) (o:X) (z:SerialCell h X) (hz:z∈(rawSerial h xs).1) :
    (Executable.stock h).shape[z.2.shapeId]?=some z.2.key ∧
    (words o xs ((Executable.stock h).nodes z.2.key))[z.2.ownerId]?=some (pegFun o z.2.pegs) := by
  simp only [rawSerial,crossRecords_val] at hz
  exact surveyBlocks_address h xs o z.2 (List.mem_product.mp hz).2
theorem rawSerial_peg_index (h:ℕ) (xs:List X) (z:SerialCell h X) (hz:z∈(rawSerial h xs).1) :
    (writtenWords xs ((Executable.stock h).nodes z.2.key)).1[z.2.ownerId]?=some z.2.pegs := by
  simp only [rawSerial,crossRecords_val] at hz
  have p:=(List.mem_product.mp hz).2
  simp only [surveyBlocks,emitBlocks_val,stampRecords_val] at p
  obtain ⟨⟨b,i⟩,_,hr⟩:=List.mem_flatMap.mp p
  exact surveyPage_raw_address b i xs z.2 hr
def stockCost (h n:ℕ) := 8*((4*n+1)+1)^2+blocksCost h n+crossCost (4*n+1) (blocksLen h n)+5
def serialUnit (h n:ℕ) := (4*n+4*h+(Executable.stock h).shape.length+16)^2
def storedSerial (h:ℕ) (xs:List X) :=
  let z:=rawSerial h xs;(z.1,z.2*serialUnit h xs.length)
theorem storedSerial_budget (h:ℕ) : ∃k:ℕ,∀ {X:Type} [Fintype X] (xs:List X),xs.length=Fintype.card X→
    (storedSerial h xs).2≤(Fintype.card X+2)^k := by
  have n:=VisitGrowth.self (id:ℕ→ℕ);let S:=Executable.stock h;have z:=VisitGrowth.const (r:=(id:ℕ→ℕ)) S.shape.length
  obtain ⟨LP,CP⟩:=survey_growth h
  have C:VisitGrowth id (blocksCost h) :=
    (((((VisitGrowth.const 5).mul z).add (VisitGrowth.const 1)).add ((VisitGrowth.const 1).add
      (z.mul ((CP.add ((VisitGrowth.const 2).mul LP)).add (VisitGrowth.const 4))))).add (VisitGrowth.const 4))
  have L:VisitGrowth id (blocksLen h):=z.mul LP
  have T:=((VisitGrowth.const 4).mul n).add (VisitGrowth.const 1)
  have G:VisitGrowth id (stockCost h) :=
    (((((VisitGrowth.const 8).mul ((T.add (VisitGrowth.const 1)).pow 2)).add C).add (cross_growth T L)).add (VisitGrowth.const 5))
  have U:VisitGrowth id (serialUnit h):=((((((VisitGrowth.const 4).mul n).add (VisitGrowth.const (4*h))).add z).add (VisitGrowth.const 16)).pow 2)
  obtain ⟨K,hK⟩:=G.mul U
  refine ⟨K,?_⟩;intro X _ xs hl
  let n:=Fintype.card X;let y:=4*n+1;let a:=physicalRange y;let b:=surveyBlocks h xs
  have H:=surveyBlocks_budget h xs;rw [hl] at H
  have len:a.1.length=y := by rw [show a.1=List.finRange y from physicalRange_val y,List.length_finRange]
  have pay: (crossRecords a.1 b.1).2≤crossCost y (blocksLen h n) := (crossRecords_cost ..).trans (crossCost_mono len.le H.2)
  have total:(rawSerial h xs).2≤stockCost h n :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (physicalRange_cost y) H.1) pay) 5
  change _*serialUnit h xs.length≤_;rw [hl];exact (Nat.mul_le_mul_right _ total).trans (hK n)
#print axioms rawSerial_eq
#print axioms rawSerial_addresses
#print axioms storedSerial_budget
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

