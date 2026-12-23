import KiwiLean.R412.SearchForestSerialTape
import KiwiLean.R412.SearchProgramPages
/-! Stored primitive inputs of the static compiler. Each clue is actually a
finite key-value word; host-only script tables can be copied by their order
before performing *any* source-dependent rejection or numerical work. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open ForestMeter
variable {h:ℕ} {X:Type}
private theorem word_len {A B:Type} (l:List A) (keys:List B) (p:List (B×A))
    (h:p∈(writtenWords l keys).1) : p.length=keys.length := by
  simpa only [List.length_map] using congrArg List.length (writtenWords_keys l keys p h)
theorem survey_words (b:Shape h) (i:ℕ) (xs:List X) (r:SurveyRow h X)
    (hr:r∈(surveyPage b i xs).1) :
    r.pegs.length=Fintype.card r.key.Nodes ∧ r.sample.length=Fintype.card r.key.Seams ∧
    r.probe.length=Fintype.card r.key.Seams := by
  rw [surveyPage_val] at hr;obtain ⟨⟨⟨p,j⟩,u,v⟩,m,rfl⟩:=List.mem_map.mp hr
  let S:=Executable.stock h;have pair:=List.mem_product.mp m
  have P:=indexed_member pair.1;have hP:=List.mem_of_getElem? P;have V:=List.mem_product.mp pair.2
  exact ⟨(word_len xs (S.nodes b) p hP).trans (S.pins_len b),
    (word_len xs (S.seams b) u V.1).trans (S.cuts_len b),(word_len xs (S.seams b) v V.2).trans (S.cuts_len b)⟩

variable [Fintype X]
theorem true_word_sizes (h:ℕ) (xs:List X) (z:SerialCell h X) (hz:z∈(storedSerial h xs).1) :
    z.2.pegs.length=Fintype.card z.2.key.Nodes ∧ z.2.sample.length=Fintype.card z.2.key.Seams ∧
    z.2.probe.length=Fintype.card z.2.key.Seams := by
  change z∈(rawSerial h xs).1 at hz
  simp only [rawSerial,crossRecords_val] at hz
  have H: z.2∈(surveyBlocks h xs).1 := (List.mem_product.mp hz).2
  simp only [surveyBlocks,emitBlocks_val,stampRecords_val] at H
  obtain ⟨⟨b,i⟩,_,hr⟩:=List.mem_flatMap.mp H;exact survey_words b i xs z.2 hr

abbrev RawPage (h:ℕ) (X:Type) [Fintype X] := Σ z:SerialCell h X, z.2.key.Script×ℕ
def physicalCopies (z:SerialCell h X) : List (RawPage h X)×ℕ :=
  let a:=stampRecords 0 z.2.key.scripts;let t:=mapRecords (fun p=>Sigma.mk z p) a.1
  (t.1,a.2+t.2+3)
def inputOf (o:X) (a:RawPage h X) : Input h X := ⟨serialMean o a.1,a.2.1⟩
theorem physicalCopies_map (o:X) (z:SerialCell h X) :
    (physicalCopies z).1.map (inputOf o)=z.2.key.scripts.map (fun p=>(⟨serialMean o z,p⟩:Input h X)) := by
  simp only [physicalCopies,mapRecords_val,stampRecords_val,List.map_map]
  let g:=fun p:z.2.key.Script=>(⟨serialMean o z,p⟩:Input h X)
  change z.2.key.scripts.zipIdx.map (fun p=>g p.1)=z.2.key.scripts.map g
  calc _ = (z.2.key.scripts.zipIdx.map Prod.fst).map g := by rw [List.map_map];rfl
       _ = _ := by rw [List.zipIdx_map_fst]
theorem physicalCopies_bounds (z:SerialCell h X) :
    (physicalCopies z).2≤9*scriptBound h+5 ∧ (physicalCopies z).1.length≤scriptBound h := by
  have C:z.2.key.scripts.length≤scriptBound h:=Finset.le_sup (f:=fun b:Shape h=>b.scripts.length) (Finset.mem_univ _)
  simp only [physicalCopies,stampRecords_cost,mapRecords_cost,stampRecords_val,List.length_zipIdx,mapRecords_val,List.length_map];omega
def listPrograms (h:ℕ) (xs:List X) :=
  let s:=storedSerial h xs;let z:=emitBlocks physicalCopies s.1
  (z.1,s.2+z.2*serialUnit h xs.length+4)
theorem listPrograms_val (h:ℕ) (xs:List X) (o:X) :
    (listPrograms h xs).1.map (inputOf o)=pages ((Executable.stock h).serial o xs) := by
  simp only [listPrograms,emitBlocks_val,List.map_flatMap,physicalCopies_map]
  rw [←rawSerial_eq h xs o,pages,List.flatMap_map];rfl
theorem listPrograms_work (h:ℕ) : ∃L:ℕ,∀ {X:Type} [Fintype X] (xs:List X) (_o:X),
    xs.length=Fintype.card X→(listPrograms h xs).2≤(Fintype.card X+2)^L := by
  obtain ⟨K,hK⟩:=storedSerial_budget h
  have n:=VisitGrowth.self (id:ℕ→ℕ);have Z:=n.add (VisitGrowth.const 2)
  have S:=VisitGrowth.const (r:=(id:ℕ→ℕ)) (Executable.stock h).shape.length
  have U:VisitGrowth id (serialUnit h):=((((((VisitGrowth.const 4).mul n).add (VisitGrowth.const (4*h))).add S).add (VisitGrowth.const 16)).pow 2)
  let c:=((9*scriptBound h+5)+2*scriptBound h+4)
  have A:=(VisitGrowth.const 1).add ((Z.pow (degree h)).mul (VisitGrowth.const c))
  obtain ⟨L,hL⟩:=((Z.pow K).add (A.mul U)).add (VisitGrowth.const 4)
  refine ⟨L,?_⟩;intro X _ xs o hx
  let n:=Fintype.card X;let s:=storedSerial h xs
  have A:=emitBlocks_cost physicalCopies s.1 _ _ (fun z _=>physicalCopies_bounds z)
  have ys:s.1.length≤(n+2)^(degree h) := by
    have e:=congrArg List.length (rawSerial_eq h xs o);rw [List.length_map] at e;rw [show s.1.length=(_root_.List.length ((Executable.stock h).serial o xs)) from e];exact Executable.serial_polynomial h o xs hx
  have bound: (emitBlocks physicalCopies s.1).2≤1+(n+2)^(degree h)*c:=A.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ys) 1)
  exact (Nat.add_le_add_right (Nat.add_le_add (hK xs hx) (Nat.mul_le_mul bound (by rw [hx]:serialUnit h xs.length≤serialUnit h n))) 4).trans (hL n)
#print axioms true_word_sizes
#print axioms listPrograms_val
#print axioms listPrograms_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
